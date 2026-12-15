module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

@[expose] public section


/-! Removing an angular integral by orthogonal invariance. -/
namespace Matrices
open MeasureTheory Submodule Metric Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem invariant_eq_of_norm_eq {α : Type*} {F : E → α}
    (hinv : ∀ (e : E ≃ₗᵢ[ℝ] E) x, F (e x) = F x) {x y : E} (h : ‖x‖ = ‖y‖) :
    F x = F y := by
  have he := hinv (ℝ ∙ (x - y))ᗮ.reflection x
  rw [reflection_sub h] at he
  exact he.symm

theorem sphere_direction_isometry (u v : sphere (0 : E) 1) :
    ∃ e : E ≃ₗᵢ[ℝ] E, e u.val = v.val :=
  ⟨(ℝ ∙ (u.val - v.val))ᗮ.reflection,
    reflection_sub ((norm_eq_of_mem_sphere u).trans (norm_eq_of_mem_sphere v).symm)⟩

variable [MeasurableSpace E]

theorem lintegral_invariant_sphere (ν : Measure (sphere (0 : E) 1))
    {F : E → ℝ≥0∞} (hinv : ∀ (e : E ≃ₗᵢ[ℝ] E) x, F (e x) = F x)
    (t : ℝ) (u₀ : sphere (0 : E) 1) :
    (∫⁻ u, F (t • u.val) ∂ν) = ν univ * F (t • u₀.val) := by
  have he (u : sphere (0 : E) 1) : F (t • u.val) = F (t • u₀.val) := by
    apply invariant_eq_of_norm_eq hinv
    rw [norm_smul, norm_smul, norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere u₀]
  rw [lintegral_congr he, lintegral_const, mul_comm]

theorem lintegral_invariant_toSphere [FiniteDimensional ℝ E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {F : E → ℝ≥0∞}
    (hinv : ∀ (e : E ≃ₗᵢ[ℝ] E) x, F (e x) = F x) (t : ℝ) (u₀ : sphere (0 : E) 1) :
    (∫⁻ u, F (t • u.val) ∂μ.toSphere) =
      (Module.finrank ℝ E : ℝ≥0∞) * μ (ball 0 1) * F (t • u₀.val) := by
  rw [lintegral_invariant_sphere μ.toSphere hinv t u₀, Measure.toSphere_apply_univ]

end Matrices
