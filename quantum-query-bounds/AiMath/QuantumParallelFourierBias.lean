module

public import AiMath.QuantumParallelFourierLower
public import AiMath.QuantumRealEffects

@[expose] public section

namespace AiMath.Quantum

open scoped BigOperators Matrix

def canonicalParallelState {n : ℕ} (q : ℕ) (u : RetainedFourier n q → ℝ)
    (x : Cube n) : RetainedFourier n q → ℝ :=
  fun S => u S*walsh S.val x

def canonicalParallelAcceptance {n : ℕ} (q : ℕ)
    (G : Matrix (RetainedFourier n q) (RetainedFourier n q) ℝ)
    (u : RetainedFourier n q → ℝ) (x : Cube n) : ℝ :=
  dotProduct (canonicalParallelState q u x) (G *ᵥ canonicalParallelState q u x)

noncomputable def canonicalAverageError {n : ℕ} (F : Cube n → ℝ) (q : ℕ)
    (G : Matrix (RetainedFourier n q) (RetainedFourier n q) ℝ)
    (u : RetainedFourier n q → ℝ) : ℝ :=
  ((2:ℝ)^n)⁻¹ * ∑ x : Cube n, (1-F x*(2*canonicalParallelAcceptance q G u x-1))/2

theorem canonicalParallelState_norm_square {n : ℕ} (q : ℕ)
    (u : RetainedFourier n q → ℝ) (x : Cube n) :
    dotProduct (canonicalParallelState q u x) (canonicalParallelState q u x) =
      ∑ S, (u S)^2 := by
  unfold dotProduct canonicalParallelState
  apply Finset.sum_congr rfl
  intro S _
  have h := walsh_sq S.val x
  calc
    (u S*walsh S.val x)*(u S*walsh S.val x) = (u S)^2*(walsh S.val x*walsh S.val x) := by ring
    _ = (u S)^2 := by rw [h, mul_one]

/-- Canonical acceptance is a genuine probability for a binary POVM. -/
theorem canonicalParallelAcceptance_bounds {n : ℕ} (q : ℕ)
    (G : Matrix (RetainedFourier n q) (RetainedFourier n q) ℝ)
    (hG : G.PosSemidef) (hGc : (1-G).PosSemidef)
    (u : RetainedFourier n q → ℝ) (hu : ∑ S, (u S)^2 = 1) (x : Cube n) :
    0 ≤ canonicalParallelAcceptance q G u x ∧ canonicalParallelAcceptance q G u x ≤ 1 := by
  have hp := hG.dotProduct_mulVec_nonneg (canonicalParallelState q u x)
  have hc := hGc.dotProduct_mulVec_nonneg (canonicalParallelState q u x)
  simp only [star_trivial] at hp hc
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
    canonicalParallelState_norm_square, hu] at hc
  constructor
  · exact hp
  · exact sub_nonneg.mp hc

/-- For a Boolean truth table the signed expression is exactly the
ordinary error: accept on the negative-sign class, reject on the positive. -/
theorem canonicalAverageError_boolean {n : ℕ} (f : Cube n → Bool) (q : ℕ)
    (G : Matrix (RetainedFourier n q) (RetainedFourier n q) ℝ)
    (u : RetainedFourier n q → ℝ) :
    canonicalAverageError (fun x => bitSign (f x)) q G u =
      ((2:ℝ)^n)⁻¹ * ∑ x : Cube n,
        if f x then canonicalParallelAcceptance q G u x else 1-canonicalParallelAcceptance q G u x := by
  unfold canonicalAverageError
  apply congrArg (((2:ℝ)^n)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro x _
  cases hx : f x <;> simp only [hx, bitSign, Bool.false_eq_true, ite_false, ite_true] <;> ring

/-- Exact uniform-input bias identity for the actual real canonical states
and actual Fourier matrix, for an arbitrary real test matrix W. -/
theorem canonical_average_bias {n : ℕ} (F : Cube n → ℝ) (q : ℕ)
    (W : Matrix (RetainedFourier n q) (RetainedFourier n q) ℝ)
    (u : RetainedFourier n q → ℝ) :
    ((2:ℝ)^n)⁻¹ * ∑ x : Cube n, F x*
      dotProduct (canonicalParallelState q u x) (W *ᵥ canonicalParallelState q u x) =
      Matrix.trace (W*(Matrix.diagonal u * retainedFourierMatrix F q * Matrix.diagonal u)) := by
  have hquad (x : Cube n) :
      dotProduct (canonicalParallelState q u x) (W *ᵥ canonicalParallelState q u x) =
        ∑ S, ∑ T, u S*u T*W S T*walsh S.val x*walsh T.val x := by
    simp only [dotProduct, canonicalParallelState, Matrix.mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    apply Finset.sum_congr rfl
    intro T _
    ring
  have hcoeff (S T : RetainedFourier n q) :
      ((2:ℝ)^n)⁻¹ * (∑ x : Cube n, F x*walsh S.val x*walsh T.val x) =
        retainedFourierMatrix F q S T := by
    change _ = signFourierMatrix F S.val T.val
    rw [signFourierMatrix_entry]
    simp only [fourier, zpow_neg, zpow_natCast, walsh_mul]
    apply congrArg (((2:ℝ)^n)⁻¹ * ·)
    apply Finset.sum_congr rfl
    intro x _
    ring
  calc
    _ = ∑ S, ∑ T, (u S*u T*W S T)*
        (((2:ℝ)^n)⁻¹ * ∑ x : Cube n, F x*walsh S.val x*walsh T.val x) := by
      simp only [hquad, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro T _
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = ∑ S, ∑ T, (u S*u T*W S T)*retainedFourierMatrix F q S T := by simp_rw [hcoeff]
    _ = _ := by
      rw [weighted_bias_trace_expansion _ W u (retainedFourierMatrix_isHermitian F q)]
      apply Finset.sum_congr rfl
      intro S _
      apply Finset.sum_congr rfl
      intro T _
      ring

/-- The literal uniform average of per-input signed errors equals the
canonical measurement's trace-bias expression. -/
theorem canonicalAverageError_eq_bias {n : ℕ} (F : Cube n → ℝ) (q : ℕ)
    (G : Matrix (RetainedFourier n q) (RetainedFourier n q) ℝ)
    (u : RetainedFourier n q → ℝ) (hu : ∑ S, (u S)^2 = 1) :
    canonicalAverageError F q G u =
      (1-Matrix.trace ((G+G-1)*(Matrix.diagonal u * retainedFourierMatrix F q * Matrix.diagonal u)))/2 := by
  have hquad (x : Cube n) :
      dotProduct (canonicalParallelState q u x) ((G+G-1) *ᵥ canonicalParallelState q u x) =
        2*canonicalParallelAcceptance q G u x-1 := by
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_add, canonicalParallelState_norm_square, hu, canonicalParallelAcceptance]
    ring
  have hones : ((2:ℝ)^n)⁻¹ * (∑ _ : Cube n, (1 : ℝ)) = 1 := by simp [Cube]
  have hb := canonical_average_bias F q (G+G-1) u
  calc
    canonicalAverageError F q G u =
      (((2:ℝ)^n)⁻¹*(∑ _ : Cube n, (1 : ℝ)) -
        ((2:ℝ)^n)⁻¹*∑ x : Cube n, F x*
          dotProduct (canonicalParallelState q u x) ((G+G-1) *ᵥ canonicalParallelState q u x))/2 := by
      unfold canonicalAverageError
      simp only [hquad, ← Finset.sum_div, Finset.sum_sub_distrib]
      ring
    _ = _ := by rw [hones, hb]

/-- Finite γ/2 lower bound for the actual uniform-input canonical error.
Only truth-table/autocorrelation conditions and a genuine binary POVM
remain; the Fourier and spectral machinery is fully discharged. -/
theorem canonicalAverageError_lower {n : ℕ}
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
        16*Real.sqrt (missingFraction n q*realFourierKappa F)) ≤ canonicalAverageError F q G u := by
  rw [canonicalAverageError_eq_bias F q G u hu]
  exact actual_parallel_fourier_error_lower F q ρ hF hρ0 hρ hcorrelation hγ G hG hGc u hu0 hu

#print axioms canonicalAverageError_eq_bias
#print axioms canonicalAverageError_lower

end AiMath.Quantum
