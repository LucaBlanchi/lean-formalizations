module

public import Matrices.PrescribedLayerBand
public import Matrices.PrescribedBands

@[expose] public section
namespace Matrices.Prescribed
open NumberField Matrix Module MeasureTheory
open scoped ENNReal
noncomputable section
variable {r n a N : ℕ} {m : Fin r → ℕ}
theorem Bands.power {D T B : ℝ} (hT : 0<T) (hD : D≤T^B) {g : Layers m} (hg : Bands m D g) :
    ∀ i,ENNReal.ofReal (T^(-B)) ≤ layerVolume (g i) ∧ layerVolume (g i) ≤ ENNReal.ofReal (T^B) := by
  intro i
  constructor
  · rw [Real.rpow_neg hT.le,ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hT _)]
    exact (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hD)).trans (hg i).1
  · exact (hg i).2.trans (ENNReal.ofReal_le_ofReal hD)

theorem detCost_power {n c : ℕ} {T : ℝ} (hT : 0≤T) (hc : detCost n≤T) :
    detCost n*T^c ≤ T^(c+1) := by
  calc
    _ ≤ T*T^c := mul_le_mul_of_nonneg_right hc (pow_nonneg hT _)
    _ = _ := by rw [pow_succ];ring

variable {K : Type} [Field K] [NumberField K]
theorem layer_chainBand_transfer (e : Fin n ≃ Fin a × FiniteIndex K)
    {q D : ℕ} {T B : ℝ} (hT : 1≤T) (hn : n≤N)
    (hq : q≠0) (hqT : (q:ℝ)≤T^D) {g : LayerGroup n} (hg : Representative q g)
    {h : AdelicGL K a} (hh : h∈centralizerCell K a)
    (hl : ENNReal.ofReal (T^(-B)) ≤ layerVolume (g*layerAction e h))
    (hu : layerVolume (g*layerAction e h) ≤ ENNReal.ofReal (T^B)) :
    h∈chainBand K a (B+(D*N:ℕ)) T :=
  ⟨hh,layer_band_transfer e hT hn hq hqT hg hl hu⟩
end
end Matrices.Prescribed
