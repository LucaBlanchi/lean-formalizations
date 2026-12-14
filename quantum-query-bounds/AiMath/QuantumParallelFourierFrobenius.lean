module

public import AiMath.QuantumParallelFourierMatrices
public import AiMath.QuantumConvolutionGap
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

namespace AiMath.Quantum

open scoped BigOperators

def missingFourierIndicator (n q : ℕ) (S : Finset (Fin n)) : ℝ :=
  if S ∈ cutoff n q then 0 else 1

theorem sum_missing_indicator_mul (n q : ℕ) (f : Finset (Fin n) → ℝ) :
    (∑ S : Finset (Fin n), missingFourierIndicator n q S * f S) =
      ∑ S : MissingFourier n q, f S.val := by
  have h := cutoff_fourier_sum_partition n q
    (fun S => missingFourierIndicator n q S*f S)
  have hr : (∑ S : RetainedFourier n q, missingFourierIndicator n q S.val*f S.val) = 0 := by
    apply Finset.sum_eq_zero
    intro S _
    simp [missingFourierIndicator, S.property]
  have hm : (∑ S : MissingFourier n q, missingFourierIndicator n q S.val*f S.val) =
      ∑ S : MissingFourier n q, f S.val := by
    apply Finset.sum_congr rfl
    intro S _
    simp [missingFourierIndicator, S.property]
  rw [hr, zero_add, hm] at h
  exact h.symm

theorem missingFourierIndicator_sum (n q : ℕ) :
    (∑ S : Finset (Fin n), missingFourierIndicator n q S) =
      (Fintype.card (MissingFourier n q) : ℝ) := by
  simpa using sum_missing_indicator_mul n q (fun _ => 1)

theorem missingFourierIndicator_square_sum (n q : ℕ) :
    (∑ S : Finset (Fin n), (missingFourierIndicator n q S)^2) =
      (Fintype.card (MissingFourier n q) : ℝ) := by
  have hp : ∀ S, (missingFourierIndicator n q S)^2 = missingFourierIndicator n q S := by
    intro S
    unfold missingFourierIndicator
    split_ifs <;> norm_num
  simp_rw [hp]
  exact missingFourierIndicator_sum n q

/-- The quadratic form of the actual entry-square matrix on the actual
missing-set indicator is precisely the squared Frobenius mass of H. -/
theorem missing_indicator_fourier_quadratic {n : ℕ} (F : Cube n → ℝ) (q : ℕ) :
    (∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
      missingFourierIndicator n q S * (signFourierMatrix F S T)^2 *
        missingFourierIndicator n q T) =
      Matrix.trace (missingFourierMatrix F q * missingFourierMatrix F q) := by
  have hsum : (∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
      missingFourierIndicator n q S * (signFourierMatrix F S T)^2 *
        missingFourierIndicator n q T) =
      ∑ S : MissingFourier n q, ∑ T : MissingFourier n q,
        (signFourierMatrix F S.val T.val)^2 := by
    calc
      _ = ∑ S : Finset (Fin n), missingFourierIndicator n q S *
          (∑ T : Finset (Fin n), missingFourierIndicator n q T * (signFourierMatrix F S T)^2) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S _
        apply Finset.sum_congr rfl
        intro T _
        ring
      _ = ∑ S : MissingFourier n q,
          (∑ T : Finset (Fin n), missingFourierIndicator n q T *
            (signFourierMatrix F S.val T)^2) := sum_missing_indicator_mul n q _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro S _
        exact sum_missing_indicator_mul n q _
  rw [hsum]
  change (∑ S : MissingFourier n q, ∑ T : MissingFourier n q,
      (signFourierMatrix F S.val T.val)^2) =
    ∑ S : MissingFourier n q, ∑ T : MissingFourier n q,
      signFourierMatrix F S.val T.val * signFourierMatrix F T.val S.val
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro T _
  have hsym := congrArg (fun M : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ =>
    M S.val T.val) (signFourierMatrix_symmetric F)
  change signFourierMatrix F T.val S.val = signFourierMatrix F S.val T.val at hsym
  rw [hsym]
  ring

/-- Applying the global Fourier spectral gap to the concrete missing-set
indicator supplies exactly the Frobenius premise of the deterministic
parallel lower bound. No independence or numerical experiment is used. -/
theorem missingFourierMatrix_frobenius_from_global_gap {n : ℕ}
    (F : Cube n → ℝ) (q : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hglobal : ∀ v : Finset (Fin n) → ℝ,
      (∑ S, ∑ T, v S * (signFourierMatrix F S T)^2 * v T) ≤
        ρ*(∑ S, (v S)^2) + (1-ρ)*(∑ S, v S)^2/(2:ℝ)^n) :
    Matrix.trace (missingFourierMatrix F q * missingFourierMatrix F q) ≤
      (Fintype.card (MissingFourier n q) : ℝ) *
        ((Fintype.card (MissingFourier n q) : ℝ)/(2:ℝ)^n + ρ) := by
  let m : ℝ := Fintype.card (MissingFourier n q)
  have h := hglobal (missingFourierIndicator n q)
  rw [missing_indicator_fourier_quadratic, missingFourierIndicator_square_sum,
    missingFourierIndicator_sum] at h
  have hmul : (1-ρ)*m^2 ≤ m^2 := by nlinarith [mul_nonneg hρ (sq_nonneg m)]
  have hsmall := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ (2:ℝ)^n)
  calc
    _ ≤ ρ*m + (1-ρ)*m^2/(2:ℝ)^n := h
    _ ≤ ρ*m + m^2/(2:ℝ)^n := add_le_add le_rfl hsmall
    _ = m*(m/(2:ℝ)^n+ρ) := by ring

/-- Full actual Fourier specialization: only the pointwise truth-table
sign condition and autocorrelation bound remain as premises. -/
theorem missingFourierMatrix_frobenius_from_autocorrelation {n : ℕ}
    (F : Cube n → ℝ) (q : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hF : ∀ x, F x*F x=1)
    (hρ : ∀ z : Cube n, z ≠ (fun _ => false) → realAutocorrelation F z ≤ ρ) :
    Matrix.trace (missingFourierMatrix F q * missingFourierMatrix F q) ≤
      (Fintype.card (MissingFourier n q) : ℝ) *
        ((Fintype.card (MissingFourier n q) : ℝ)/(2:ℝ)^n + ρ) := by
  apply missingFourierMatrix_frobenius_from_global_gap F q ρ hρ0
  exact fourier_square_global_gap F ρ hF hρ

#print axioms missingFourierMatrix_frobenius_from_global_gap

end AiMath.Quantum
