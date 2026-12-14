module

public import AiMath.QuantumMatrixMeasurement
public import AiMath.QuantumMatrixProjection

@[expose] public section

namespace AiMath.Quantum

open scoped BigOperators Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Error bound for the actual explicit measurement and unnormalized
interrogation column. This is purely finite matrix mathematics; realizing
the column with a bounded-query circuit is a separate model bridge. -/
theorem interrogation_column_error_le
    (P F : Matrix ι ι ℝ) (x : ι) (s : ℝ)
    (hPt : P.transpose = P) (hP : P * P = P)
    (hFt : F.transpose = F) (hF : F.transpose * F = 1)
    (hs : s*s = 1) (hFx : F *ᵥ Pi.single x 1 = s • Pi.single x 1) :
    dotProduct (P *ᵥ Pi.single x 1)
      (interrogationEffect (P * F * P) (-s) *ᵥ (P *ᵥ Pi.single x 1)) ≤
      (1/2 : ℝ) * (1 - P x x) := by
  let e : ι → ℝ := Pi.single x 1
  let A := P * F * P
  have hAt : A.transpose = A := by dsimp [A]; simp [hPt, hFt, mul_assoc]
  have hA : A.IsHermitian := by simpa [Matrix.IsHermitian] using hAt
  have hM : (1 + (-s) • A).transpose = 1 - s • A := by
    simp [hAt, sub_eq_add_neg]
  have hres : (1 + (-s) • A).transpose *ᵥ (P *ᵥ e) =
      s • ((P * F * (1-P)) *ᵥ e) := by
    rw [hM]
    exact projected_sign_residual P F e s hP hs hFx
  have hmass : (∑ i, (((1-P) *ᵥ e) i)^2) = 1 - P x x := by
    simpa [e, Matrix.mulVec_single_one] using
      complementary_projection_column_square_sum P hPt hP x
  have hcon := projected_orthogonal_square_sum_le P F hPt hP hF ((1-P) *ᵥ e)
  rw [Matrix.mulVec_mulVec, hmass] at hcon
  have hnorm : (∑ i, ((s • ((P * F * (1-P)) *ᵥ e)) i)^2) =
      ∑ i, (((P * F * (1-P)) *ᵥ e) i)^2 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [show s^2 = 1 by simpa [pow_two] using hs, one_mul]
  have hquad := interrogationEffect_quadratic_le A hA (-s) (P *ᵥ e)
  rw [hres, hnorm] at hquad
  exact hquad.trans (mul_le_mul_of_nonneg_left hcon (by norm_num))

/-- Normalized version of the measurement bound, giving the literal
γ/(2α) coefficient when P has diagonal α. -/
theorem normalized_interrogation_error_le
    (P F : Matrix ι ι ℝ) (x : ι) (s : ℝ)
    (hPt : P.transpose = P) (hP : P * P = P)
    (hFt : F.transpose = F) (hF : F.transpose * F = 1)
    (hs : s*s = 1) (hFx : F *ᵥ Pi.single x 1 = s • Pi.single x 1)
    (hα : 0 < P x x) :
    let ψ := (Real.sqrt (P x x))⁻¹ • (P *ᵥ Pi.single x 1)
    dotProduct ψ (interrogationEffect (P * F * P) (-s) *ᵥ ψ) ≤
      (1 - P x x) / (2 * P x x) := by
  let c := (Real.sqrt (P x x))⁻¹
  have hc : c^2 = (P x x)⁻¹ := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt hα.le]
  have h := interrogation_column_error_le P F x s hPt hP hFt hF hs hFx
  have hmul := mul_le_mul_of_nonneg_left h (sq_nonneg c)
  change dotProduct (c • (P *ᵥ Pi.single x 1))
      (interrogationEffect (P * F * P) (-s) *ᵥ (c • (P *ᵥ Pi.single x 1))) ≤ _
  simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  calc
    _ = c^2 * dotProduct (P *ᵥ Pi.single x 1)
        (interrogationEffect (P * F * P) (-s) *ᵥ (P *ᵥ Pi.single x 1)) := by ring
    _ ≤ c^2 * ((1/2 : ℝ) * (1-P x x)) := hmul
    _ = (1-P x x)/(2*P x x) := by rw [hc]; field_simp

#print axioms normalized_interrogation_error_le

end AiMath.Quantum
