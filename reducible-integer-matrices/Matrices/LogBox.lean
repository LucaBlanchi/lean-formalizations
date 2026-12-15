module

public import Matrices.GapCube
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section


open Real MeasureTheory
namespace Matrices
noncomputable section

def gapBox (n : ℕ) (T c d : ℝ) : Set (Fin n → ℝ) :=
  Set.univ.pi (fun _ => Set.Icc (-c) (d * log T))

def gapWeight {n : ℕ} (T : ℝ) (v : Fin n → ℝ) :=
  ∏ i, max T⁻¹ (exp (-v i))

/-- After changing to the two determinant variables and internal gaps,
only the first block determinant contributes a logarithm. -/
theorem log_box (k l : ℕ) {T c d A B : ℝ} (hT : 1 ≤ T)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (∫ p in (Set.Icc (-A) A ×ˢ Set.Icc (-(B*log T)) (B*log T)) ×ˢ
        (gapBox k T c d ×ˢ gapBox l T c d),
        gapWeight T p.2.1 * gapWeight T p.2.2) ≤
      4*A*B*(c+d+exp c)^(k+l)*log T := by
  have ht := log_nonneg hT
  have h (n : ℕ) : 0 ≤ ∫ v in gapBox n T c d, gapWeight T v :=
    integral_nonneg fun v => Finset.prod_nonneg fun _ _ =>
      (exp_pos _).le.trans (le_max_right ..)
  rw [← show (fun p : (ℝ × ℝ) × (Fin k → ℝ) × (Fin l → ℝ) =>
      1 * (gapWeight T p.2.1 * gapWeight T p.2.2)) =
      (fun p => gapWeight T p.2.1 * gapWeight T p.2.2) by simp]
  simp only [Measure.volume_eq_prod]
  rw [setIntegral_prod_mul (fun _ => (1:ℝ)) (fun p : (Fin k → ℝ) × (Fin l → ℝ) => gapWeight T p.1 * gapWeight T p.2),
    setIntegral_prod_mul (gapWeight T) (gapWeight T)]
  rw [setIntegral_const, Measure.real, Measure.prod_prod, ENNReal.toReal_mul,
    Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by linarith [mul_nonneg hB ht]), smul_eq_mul, mul_one]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (gap_cube_uniform k hT hc hd) (gap_cube_uniform l hT hc hd)
      (h l) (by positivity)) (mul_nonneg (by linarith) (by linarith [mul_nonneg hB ht]))).trans ?_
  rw [pow_add]
  exact le_of_eq (by ring)
end
end Matrices
