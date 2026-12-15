module

public import Matrices.QRColumnStep

@[expose] public section


/-! Scalar row coordinates along a unit vector in the QR recursion. -/
namespace Matrices
open MeasureTheory Submodule Metric Set Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : sphere (0 : E) 1)

noncomputable def unitLine : ℝ ≃ₗᵢ[ℝ] (ℝ ∙ u.val) where
  toLinearEquiv := LinearEquiv.toSpanNonzeroSingleton ℝ E u.val (ne_zero_of_mem_unit_sphere u)
  norm_map' t := by
    change ‖t • u.val‖ = ‖t‖
    rw [norm_smul, norm_eq_of_mem_sphere u, mul_one]

@[simp] theorem unitLine_apply (t : ℝ) : (unitLine u t : E) = t • u.val := rfl

variable [MeasurableSpace E] [BorelSpace E] {k : ℕ}

theorem unitLine_preserving : MeasurePreserving (unitLine u) :=
  (unitLine u).measurePreserving

theorem unitLine_pi_preserving :
    MeasurePreserving (fun c : Fin k → ℝ => fun j => unitLine u (c j)) :=
  volume_preserving_pi (α' := fun _ => ℝ) (β' := fun _ => ℝ ∙ u.val)
    (fun _ => unitLine_preserving u)

theorem lintegral_unitLine_pi (G : (Fin k → ℝ ∙ u.val) → ℝ≥0∞) :
    (∫⁻ t, G t) = ∫⁻ c : Fin k → ℝ, G (fun j => unitLine u (c j)) := by
  let e : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ ∙ u.val) :=
    MeasurableEquiv.piCongrRight (fun _ => (unitLine u).toHomeomorph.toMeasurableEquiv)
  exact MeasurePreserving.lintegral_map_equiv G e (unitLine_pi_preserving u)

theorem qr_column_scalar [FiniteDimensional ℝ E] [Nontrivial E] {F : (Fin (k+1) → E) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ v, F v) = ∫⁻ u : sphere (0 : E) 1,
      (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a ^ (finrank ℝ E - 1)) *
        ∫⁻ c : Fin k → ℝ, ∫⁻ w : Fin k → (ℝ ∙ u.val)ᗮ,
          F (Fin.cons (a • u.val) (fun j => c j • u.val + (w j : E))))
      ∂(volume : Measure E).toSphere := by
  rw [qr_column_step hF]
  apply lintegral_congr
  intro v
  apply lintegral_congr
  intro a
  rw [lintegral_unitLine_pi v]
  rfl

end Matrices
