module

public import AiMath.QuantumParallelFourierDimensions
public import AiMath.QuantumConvolutionGap

@[expose] public section

namespace AiMath.Quantum

open scoped BigOperators

def retainedFourierExtension (n q : ℕ) (u : RetainedFourier n q → ℝ)
    (S : Finset (Fin n)) : ℝ :=
  if h : S ∈ cutoff n q then u ⟨S,h⟩ else 0

@[simp] theorem retainedFourierExtension_at (n q : ℕ) (u : RetainedFourier n q → ℝ)
    (S : RetainedFourier n q) : retainedFourierExtension n q u S.val = u S := by
  simp [retainedFourierExtension, S.property]

theorem sum_retained_extension_mul (n q : ℕ) (u : RetainedFourier n q → ℝ)
    (f : Finset (Fin n) → ℝ) :
    (∑ S : Finset (Fin n), retainedFourierExtension n q u S*f S) =
      ∑ S : RetainedFourier n q, u S*f S.val := by
  have h := cutoff_fourier_sum_partition n q (fun S => retainedFourierExtension n q u S*f S)
  have hr : (∑ S : RetainedFourier n q, retainedFourierExtension n q u S.val*f S.val) =
      ∑ S : RetainedFourier n q, u S*f S.val := by simp
  have hm : (∑ S : MissingFourier n q, retainedFourierExtension n q u S.val*f S.val) = 0 := by
    apply Finset.sum_eq_zero
    intro S _
    simp [retainedFourierExtension, S.property]
  rw [hr, hm, add_zero] at h
  exact h.symm

theorem retainedFourierExtension_sum (n q : ℕ) (u : RetainedFourier n q → ℝ) :
    (∑ S : Finset (Fin n), retainedFourierExtension n q u S) =
      ∑ S : RetainedFourier n q, u S := by
  simpa using sum_retained_extension_mul n q u (fun _ => 1)

theorem retainedFourierExtension_square_sum (n q : ℕ) (u : RetainedFourier n q → ℝ) :
    (∑ S : Finset (Fin n), (retainedFourierExtension n q u S)^2) =
      ∑ S : RetainedFourier n q, (u S)^2 := by
  simpa only [pow_two, retainedFourierExtension_at] using
    sum_retained_extension_mul n q u (retainedFourierExtension n q u)

theorem retained_extension_fourier_quadratic {n : ℕ} (F : Cube n → ℝ) (q : ℕ)
    (u : RetainedFourier n q → ℝ) :
    (∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
      retainedFourierExtension n q u S * (signFourierMatrix F S T)^2 *
        retainedFourierExtension n q u T) =
      ∑ S : RetainedFourier n q, ∑ T : RetainedFourier n q,
        u S*(retainedFourierMatrix F q S T)^2*u T := by
  calc
    _ = ∑ S : Finset (Fin n), retainedFourierExtension n q u S *
        (∑ T : Finset (Fin n), retainedFourierExtension n q u T*(signFourierMatrix F S T)^2) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      apply Finset.sum_congr rfl
      intro T _
      ring
    _ = ∑ S : RetainedFourier n q, u S *
        (∑ T : Finset (Fin n), retainedFourierExtension n q u T*(signFourierMatrix F S.val T)^2) :=
      sum_retained_extension_mul n q u _
    _ = ∑ S : RetainedFourier n q, u S *
        (∑ T : RetainedFourier n q, u T*(signFourierMatrix F S.val T.val)^2) := by
      apply Finset.sum_congr rfl
      intro S _
      rw [sum_retained_extension_mul]
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      apply Finset.sum_congr rfl
      intro T _
      dsimp [retainedFourierMatrix]
      ring

/-- The actual retained Fourier quadratic bound, obtained from the full
autocorrelation gap by zero extension of arbitrary real weights. -/
theorem retainedFourierMatrix_gap_raw {n : ℕ} (F : Cube n → ℝ) (q : ℕ) (ρ : ℝ)
    (hF : ∀ x, F x*F x=1)
    (hρ : ∀ z : Cube n, z ≠ (fun _ => false) → realAutocorrelation F z ≤ ρ)
    (u : RetainedFourier n q → ℝ) :
    (∑ S, ∑ T, u S*(retainedFourierMatrix F q S T)^2*u T) ≤
      ρ*(∑ S, (u S)^2)+(1-ρ)*(∑ S, u S)^2/(2:ℝ)^n := by
  have h := fourier_square_global_gap F ρ hF hρ (retainedFourierExtension n q u)
  rw [retained_extension_fourier_quadratic, retainedFourierExtension_square_sum,
    retainedFourierExtension_sum] at h
  exact h

/-- The exact normalized spectral-gap premise of the deterministic
lower theorem, now discharged for the actual Fourier matrix. -/
theorem retainedFourierMatrix_gap {n : ℕ} (F : Cube n → ℝ) (q : ℕ) (ρ : ℝ)
    (hF : ∀ x, F x*F x=1)
    (hρ : ∀ z : Cube n, z ≠ (fun _ => false) → realAutocorrelation F z ≤ ρ)
    (u : RetainedFourier n q → ℝ) (hu : ∑ S, (u S)^2 = 1) :
    (∑ S, ∑ T, u S*(retainedFourierMatrix F q S T)^2*u T) ≤
      (1-missingFraction n q)*(∑ S, u S*retainedUniformWeight n q)^2 +
      ρ*(1-(1-missingFraction n q)*(∑ S, u S*retainedUniformWeight n q)^2) := by
  have h := retainedFourierMatrix_gap_raw F q ρ hF hρ u
  rw [hu, mul_one] at h
  have hnorm : (1-missingFraction n q)*(∑ S, u S*retainedUniformWeight n q)^2 =
      (∑ S, u S)^2/(2:ℝ)^n := by
    have hd : (0:ℝ) < Fintype.card (RetainedFourier n q) := by
      exact_mod_cast retainedFourier_card_pos n q
    have hN : (2:ℝ)^n ≠ 0 := by positivity
    rw [← retainedFraction_eq_one_sub_missing, ← Finset.sum_mul,
      mul_pow, retainedUniformWeight_sq]
    field_simp [hd.ne', hN]
  calc
    _ ≤ ρ+(1-ρ)*(∑ S, u S)^2/(2:ℝ)^n := h
    _ = _ := by rw [hnorm]; ring

#print axioms retainedFourierMatrix_gap

end AiMath.Quantum
