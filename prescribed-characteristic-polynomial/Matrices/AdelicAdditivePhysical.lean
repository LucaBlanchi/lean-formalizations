module

public import Matrices.AdelicAdditivePhysicalBox
public import Matrices.AdelicAdditiveRectScale
public import Matrices.CentralizerPhysicalInvariant

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section

variable {n m : ℕ}

theorem layerVolume_inv (g : LayerGroup n) : layerVolume g⁻¹ = (layerVolume g)⁻¹ := by
  rw [← physicalGL_volume,← physicalGL_volume]
  change adelicImageVolume (physicalGL g)⁻¹ = _
  have he := adelicImageVolume_mul (physicalGL g)⁻¹ (physicalGL g)
  rw [inv_mul_cancel,adelicImageVolume_one] at he
  rw [← one_mul (adelicImageVolume (physicalGL g))⁻¹, he, mul_assoc,
    ENNReal.mul_inv_cancel (adelicImageVolume_ne_zero _) (adelicImageVolume_ne_top _),mul_one]

theorem physicalTest_integral (g : LayerGroup n) (h : LayerGroup m) (T : ℝ) :
    (∫⁻ Z, physicalTest g h T Z ∂additiveGrid (Fin n) (Fin m) ratAdeleHaar) =
      layerVolume g⁻¹ ^ m * layerVolume h ^ n * ENNReal.ofReal (2*T)^(n*m) := by
  let f := (physicalBox n m T).indicator (fun _ => (1:ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator (physicalBox_measurable n m T)
  rw [← (physicalSplit_preserving n m).lintegral_comp (physicalTest_measurable g h T)]
  simp_rw [physicalTest_split]
  rw [rect_scale_lintegral (physicalGL g) (physicalGL h) hf,physicalGL_volume,
    show adelicImageVolume (physicalGL g)⁻¹ = layerVolume g⁻¹ from physicalGL_volume g⁻¹]
  unfold f
  rw [lintegral_indicator (physicalBox_measurable n m T),setLIntegral_const,one_mul,physicalBox_mass]

end
end Matrices.Prescribed
