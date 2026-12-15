module

public import Matrices.ComplexInverseJacobian
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

namespace Matrices
open Matrix
open scoped Matrix.Norms.Operator

/-- Differentiability of inversion in the real chart, in an operator norm. -/
theorem real_matrix_inverse_derivative {a : ℕ} (A : Matrix (Fin a) (Fin a) ℝ)
    (ha : A.det ≠ 0) :
    HasFDerivAt (fun B : Matrix (Fin a) (Fin a) ℝ => B⁻¹)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin a) (Fin a) ℝ) A⁻¹ A⁻¹) A := by
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr ha)
  obtain ⟨u,rfl⟩ := hu
  simpa only [Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit] using
    hasFDerivAt_ringInverse (𝕜 := ℝ) u

end Matrices

namespace Matrices
open Matrix
open scoped Matrix.Norms.Operator

/-- The derivative determinant is independent of the chosen matrix norm. -/
theorem real_matrix_inverse_jacobian {a : ℕ} (Z : Matrix (Fin a) (Fin a) ℝ) :
    |LinearMap.det ((-ContinuousLinearMap.mulLeftRight ℝ
      (Matrix (Fin a) (Fin a) ℝ) Z Z).toLinearMap)| = |Z.det|^(2*a) := by
  have he : (-ContinuousLinearMap.mulLeftRight ℝ
      (Matrix (Fin a) (Fin a) ℝ) Z Z).toLinearMap = -matrix_transport Z Z := by
    ext X i j
    rfl
  rw [he]
  exact inverse_tangent_abs_det a Z

end Matrices

namespace Matrices
open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.Operator

/-- The change of variables Y ↦ Y⁻¹ on any measurable set of nonsingular matrices. -/
theorem real_matrix_inverse_lintegral {a : ℕ}
    (μ : Measure (Matrix (Fin a) (Fin a) ℝ)) [μ.IsAddHaarMeasure]
    {s : Set (Matrix (Fin a) (Fin a) ℝ)} (hs : MeasurableSet s)
    (hdet : ∀ A ∈ s, A.det ≠ 0)
    (g : Matrix (Fin a) (Fin a) ℝ → ℝ≥0∞) :
    (∫⁻ Z in (fun A => A⁻¹) '' s, g Z ∂μ) =
      ∫⁻ A in s, ENNReal.ofReal (|A⁻¹.det|^(2*a)) * g A⁻¹ ∂μ := by
  let hb : BorelSpace (Matrix (Fin a) (Fin a) ℝ) :=
    inferInstanceAs (BorelSpace (Fin a → Fin a → ℝ))
  have hd : ∀ A ∈ s, HasFDerivWithinAt (fun B : Matrix (Fin a) (Fin a) ℝ => B⁻¹)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin a) (Fin a) ℝ) A⁻¹ A⁻¹) s A :=
    fun A hA => (real_matrix_inverse_derivative A (hdet A hA)).hasFDerivWithinAt
  have hi : Set.InjOn (fun A : Matrix (Fin a) (Fin a) ℝ => A⁻¹) s := by
    intro A hA B hB he
    have hh := congrArg (fun Z : Matrix (Fin a) (Fin a) ℝ => Z⁻¹) he
    simpa only [Matrix.nonsing_inv_nonsing_inv A (isUnit_iff_ne_zero.mpr (hdet A hA)),
      Matrix.nonsing_inv_nonsing_inv B (isUnit_iff_ne_zero.mpr (hdet B hB))] using hh
  have h := @lintegral_image_eq_lintegral_abs_det_fderiv_mul _ _ _ _ s _ _ _ hb μ
    ‹μ.IsAddHaarMeasure› hs hd hi g
  simpa only [real_matrix_inverse_jacobian] using h

end Matrices
