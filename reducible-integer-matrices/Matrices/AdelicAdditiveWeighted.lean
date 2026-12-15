module

public import Matrices.AdelicAdditiveSingular
public import Matrices.PrescribedGLIntegral

@[expose] public section

namespace Matrices
open Matrix MeasureTheory Prescribed
open scoped ENNReal
noncomputable section

variable {n : ℕ}

theorem additiveReal_weighted {f : Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ g, (ENNReal.ofReal ‖g.val.det‖)^n * f g.val ∂realGLHaar (Fin n)) =
      ∫⁻ A, f A ∂matrixVolume (Fin n) (Fin n) := by
  let F (A : Matrix (Fin n) (Fin n) ℝ) := (ENNReal.ofReal ‖A.det‖)^n * f A
  have hm : Measurable F := ((continuous_id.matrix_det.norm.measurable.ennreal_ofReal).pow_const _).mul hf
  change (∫⁻ g, F g.val ∂realGLHaar (Fin n)) = _
  rw [← lintegral_map hm real_val_embedding.measurable,(realGL_mass _).map_eq,
    realHaar,lintegral_withDensity_eq_lintegral_mul _ measurable_realWeight hm]
  apply lintegral_congr_ae
  have hh : ∀ᵐ A ∂matrixVolume (Fin n) (Fin n), A.det ≠ 0 :=
    ae_minor_det_ne_zero (Function.Embedding.refl (Fin n))
  filter_upwards [hh] with A ha
  simp only [Pi.mul_apply,realWeight,F]
  rw [Fintype.card_fin,Real.norm_eq_abs,← ENNReal.ofReal_pow (abs_nonneg _),← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity),← mul_pow,inv_mul_cancel₀ (abs_ne_zero.mpr ha),
    one_pow,ENNReal.ofReal_one,one_mul]

theorem additiveComplex_weighted {f : Csq n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ g, ((ENNReal.ofReal ‖g.val.det‖)^2)^n * f g.val ∂complexGLHaar n) =
      (2:ℝ≥0∞)^(n*n) * ∫⁻ A, f A ∂complexVol n := by
  let F (A : Csq n) := ((ENNReal.ofReal ‖A.det‖)^2)^n * f A
  have hm : Measurable F :=
    (((continuous_id.matrix_det.norm.measurable.ennreal_ofReal).pow_const _).pow_const _).mul hf
  change (∫⁻ g, F g.val ∂complexGLHaar n) = _
  rw [← lintegral_map hm complex_val_embedding.measurable,(complexGL_mass _).map_eq,
    complexHaar,lintegral_smul_measure,smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ measurable_complexWeight hm]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [additive_complex_ae n] with A ha
  simp only [Pi.mul_apply,complexWeight,F]
  rw [← pow_mul,← ENNReal.ofReal_pow (norm_nonneg _),← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity),← mul_pow,inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha),
    one_pow,ENNReal.ofReal_one,one_mul]

end
end Matrices
