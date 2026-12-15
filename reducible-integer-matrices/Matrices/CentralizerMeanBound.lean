module

public import Matrices.AdelicAdditiveColumnRatio
public import Matrices.CentralizerSquare

@[expose] public section

namespace Matrices
open NumberField MeasureTheory
open scoped ENNReal
noncomputable section

theorem centralizer_iterate (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    centralizerW K (n+1) ≤ centralizerConstant (Module.finrank ℚ K) n *
      adelicSqrtDiscr K ^ ((n+1)^2 - 1) * centralizerW K 1 :=
  centralizer_unit_bound K (fun _ _ b hb => additive_column_ratio K b hb) n

theorem centralizer_mean_bound (K : Type*) [Field K] [NumberField K] (n : ℕ)
    {T B : ℝ} (hT : 2 ≤ T) (hB : 0 ≤ B) :
    canonicalAdelicHaar K (n+1) (centralizerCell K (n+1) ∩
        {g | adelicAdditiveModule g ∈ Set.Icc (T^(-B)) (T^B)}) ≤
      ENNReal.ofReal ((2*B+1)/Real.log 2 * Real.log T) *
        (centralizerConstant (Module.finrank ℚ K) n *
          adelicSqrtDiscr K ^ ((n+1)^2 - 1) * centralizerW K 1) := by
  refine le_trans ?_ (mul_le_mul_right (centralizer_iterate K n) _)
  apply le_trans _ (centralizerBand_closed_bound (Nat.succ_pos n) (canonicalAdelicHaar K (n+1)) hT hB)
  rw [← Measure.measure_preimage_inv (canonicalAdelicHaar K (n+1))
    (adelicPrincipalDomain K (n+1) ∩ _)]
  apply measure_mono
  rintro g ⟨hg,hlo,hhi⟩
  have ht : 0 < T := by linarith
  have hp := adelicAdditiveModule_pos g
  have hm : adelicAdditiveModule g⁻¹ * adelicAdditiveModule g = 1 := by
    rw [←map_mul,inv_mul_cancel,map_one]
  rw [Real.rpow_neg ht.le] at hlo ⊢
  refine ⟨hg,?_,?_⟩
  · rw [← mul_le_mul_iff_left₀ hp,hm,inv_mul_le_iff₀ (by positivity : 0 < T^B),mul_one]
    exact hhi
  · rw [← mul_le_mul_iff_left₀ hp,hm]
    rw [inv_le_iff_one_le_mul₀ (by positivity : 0 < T^B)] at hlo
    simpa only [mul_comm] using hlo

end
end Matrices
