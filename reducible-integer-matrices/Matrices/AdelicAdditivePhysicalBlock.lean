module

public import Matrices.AdelicAdditivePhysical
public import Matrices.AdelicAdditiveThetaMajorize
public import Matrices.PrescribedAmbientTest

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section

variable {n m : ℕ}

def physicalBlock (g : LayerGroup n) (h : LayerGroup m) (T : ℝ) (Y : RectAdelic ℚ n m) :=
  physicalTest g h T (physicalSplit Y)

theorem physicalBlock_measurable (g : LayerGroup n) (h : LayerGroup m) (T : ℝ) :
    Measurable (physicalBlock g h T) :=
  (physicalTest_measurable g h T).comp (physicalSplit_preserving n m).measurable

theorem physicalBlock_one (g : LayerGroup n) (h : LayerGroup m) (T : ℝ)
    (Y : RectAdelic ℚ n m) (hr : frob (g.1.val * Y.map ratArch * h.1.inv) ≤ T)
    (hf : ∀ i j, (g.2.val * Y.map ratFinite * h.2.inv) i j ∈ finInt ℚ) :
    physicalBlock g h T Y = 1 := by
  have he : physicalSplit Y ∈ physicalRegion g h T :=
    ⟨fun i j => (frob_entry _ i j).trans hr,hf⟩
  rw [physicalBlock,physicalTest,Set.indicator_of_mem he]

theorem physicalBlock_integral (g : LayerGroup n) (h : LayerGroup m) (T : ℝ) :
    (∫⁻ Z, physicalBlock g h T Z ∂rectHaar ℚ n m) =
      layerVolume g⁻¹ ^ m * layerVolume h ^ n * ENNReal.ofReal (2*T)^(n*m) :=
  ((physicalSplit_preserving n m).lintegral_comp (physicalTest_measurable g h T)).trans
    (physicalTest_integral g h T)

def physicalJac (g : LayerGroup n) (h : LayerGroup m) :=
  layerVolume g ^ m * layerVolume h⁻¹ ^ n

theorem layerVolume_cancel (g : LayerGroup n) : layerVolume g * layerVolume g⁻¹ = 1 := by
  rw [layerVolume_inv,← physicalGL_volume]
  exact ENNReal.mul_inv_cancel (adelicImageVolume_ne_zero _) (adelicImageVolume_ne_top _)

theorem physicalJac_integral (g : LayerGroup n) (h : LayerGroup m) (T : ℝ) :
    physicalJac g h * (∫⁻ Z, physicalBlock g h T Z ∂rectHaar ℚ n m) =
      ENNReal.ofReal (2*T)^(n*m) := by
  rw [physicalJac,physicalBlock_integral,← mul_assoc,mul_mul_mul_comm,
    ← mul_pow,← mul_pow,layerVolume_cancel,mul_comm (layerVolume h⁻¹),layerVolume_cancel,
    one_pow,one_pow,mul_one,one_mul]

end
end Matrices.Prescribed
