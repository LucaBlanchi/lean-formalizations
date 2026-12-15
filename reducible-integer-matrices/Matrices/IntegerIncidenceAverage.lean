module

public import Matrices.AveragingNeighborhood
public import Matrices.UnimodularMeasure
public import Matrices.IncidenceAverage
public import Mathlib.Data.Int.Order.Units

@[expose] public section


namespace Matrices
open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise

variable {n : ℕ}

theorem integralGLMap_abs_det (γ : GL (Fin n) ℤ) :
    |(integralGLMap n γ).val.det| = 1 := by
  have hd : IsUnit γ.val.det := γ.val.isUnit_iff_isUnit_det.mp γ.isUnit
  change |(γ.val.map (Int.cast : ℤ → ℝ)).det| = 1
  rw [← Int.cast_det, ← Int.cast_abs, Int.isUnit_iff_abs_eq.mp hd, Int.cast_one]

noncomputable def integralRightEquiv (γ : GL (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℝ ≃ᵐ Matrix (Fin n) (Fin n) ℝ where
  toFun X := X * (integralGLMap n γ).val
  invFun X := X * (integralGLMap n γ⁻¹).val
  left_inv X := by simp [Matrix.mul_assoc]
  right_inv X := by simp [Matrix.mul_assoc]
  measurable_toFun := (right_unimodular_preserving (integralGLMap_abs_det γ)).measurable
  measurable_invFun := (right_unimodular_preserving (integralGLMap_abs_det γ⁻¹)).measurable

@[simp] theorem integralRightEquiv_apply (γ : GL (Fin n) ℤ) (X : Matrix (Fin n) (Fin n) ℝ) :
    integralRightEquiv γ X = X * (integralGLMap n γ).val := rfl

theorem integralRightEquiv_preserving (γ : GL (Fin n) ℤ) :
    MeasurePreserving (integralRightEquiv γ) (matrixVolume (Fin n) (Fin n))
      (matrixVolume (Fin n) (Fin n)) :=
  right_unimodular_preserving (integralGLMap_abs_det γ)

/-- One neighbourhood works simultaneously for every measurable incidence weight. -/
theorem integer_incidence_average (n : ℕ) :
    ∃ Ω : Set (Matrix (Fin n) (Fin n) ℝ), IsOpen Ω ∧ 1 ∈ Ω ∧
      0 < matrixVolume (Fin n) (Fin n) Ω ∧ matrixVolume (Fin n) (Fin n) Ω ≠ ⊤ ∧
      (∀ X ∈ Ω, IsUnit X ∧ ‖X‖ < 2 ∧ ‖X⁻¹‖ < 2) ∧
      ∀ {D : Set (Matrix (Fin n) (Fin n) ℝ)} {f : Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞}
        {c : ℝ≥0∞}, MeasurableSet D → Measurable f →
        (∀ X ∈ Ω, c ≤ ∑' γ : GL (Fin n) ℤ, D.indicator f (X * (integralGLMap n γ).val)) →
        c * matrixVolume (Fin n) (Fin n) Ω ≤ ∫⁻ y in D, f y ∂matrixVolume (Fin n) (Fin n) := by
  obtain ⟨Ω,ho,h1,hp,hf,hb,hd⟩ := averaging_neighborhood n
  refine ⟨Ω,ho,h1,hp,hf,hb,?_⟩
  intro D f c hD hm hc
  have : Countable (Matrix (Fin n) (Fin n) ℤ) := inferInstanceAs (Countable (Fin n → Fin n → ℤ))
  have : Countable (GL (Fin n) ℤ) := Function.Injective.countable Units.val_injective
  exact incidence_average (e := integralRightEquiv) integralRightEquiv_preserving
    ho.measurableSet hd hD hm hc

end Matrices
