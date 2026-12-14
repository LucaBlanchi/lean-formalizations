module

public import AiMath.QuantumConvolutionGap
public import AiMath.QuantumProbabilityHighProbability

@[expose] public section

namespace AiMath.Quantum
open OdlyzkoPoonen
open scoped BigOperators

/-- The probability and matrix blocks use the same literal autocorrelation. -/
theorem realAutocorrelation_signs_eq {n : ℕ} (w : Cube n → Bool) (z : Cube n) :
    realAutocorrelation (fun x => fairSign (w x)) z =
      finiteAutocorrelation (cubeTranslate z) w := by
  unfold realAutocorrelation finiteAutocorrelation uniformAverage
  simp only [Cube,Fintype.card_pi,Fintype.card_bool,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,div_eq_mul_inv]
  ring

/-- Concrete random-sign version of the global Fourier quadratic bound. -/
theorem sign_fourier_global_gap {n : ℕ} (w : Cube n → Bool) (ρ : ℝ)
    (hrho : ∀ z : Cube n, z ≠ (fun _ => false) →
      |finiteAutocorrelation (cubeTranslate z) w| ≤ ρ)
    (v : Finset (Fin n) → ℝ) :
    (∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
      v S*(signFourierMatrix (fun x => fairSign (w x)) S T)^2*v T) ≤
      ρ*(∑ S : Finset (Fin n),(v S)^2) +
      (1-ρ)*(∑ S : Finset (Fin n),v S)^2/(2:ℝ)^n := by
  apply fourier_square_global_gap
  · intro x
    simpa [pow_two] using fairSign_sq (w x)
  · intro z hz
    rw [realAutocorrelation_signs_eq]
    exact (le_abs_self _).trans (hrho z hz)

#print axioms realAutocorrelation_signs_eq
#print axioms sign_fourier_global_gap
end AiMath.Quantum
