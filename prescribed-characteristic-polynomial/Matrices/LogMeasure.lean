module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Matrices.LogBox
public import Matrices.TwoBlocks
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section


open MeasureTheory Real
namespace Matrices

theorem log_measure (k l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T c d A B : ℝ}, 1 ≤ T → 0 ≤ c → 0 ≤ d → 0 ≤ A → 0 ≤ B →
    (∫ p in (Set.Icc (-A) A ×ˢ Set.Icc (-(B*log T)) (B*log T)) ×ˢ
        (gapBox k T c d ×ˢ gapBox l T c d),
        gapWeight T p.2.1 * gapWeight T p.2.2 ∂(volume.map (twoBlocks k l))) ≤
      C * (4*A*B*(c+d+exp c)^(k+l)*log T) := by
  have : (volume : Measure ((Fin (k+1) → ℝ) × (Fin (l+1) → ℝ))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
  have : (volume : Measure ((ℝ × ℝ) × (Fin k → ℝ) × (Fin l → ℝ))).IsAddHaarMeasure := by
    have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
    have : (volume : Measure ((Fin k → ℝ) × (Fin l → ℝ))).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
    rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
  let μ := volume.map (twoBlocks k l)
  have : μ.IsAddHaarMeasure := Measure.MapLinearEquiv.isAddHaarMeasure volume (twoBlocks k l)
  have he := Measure.isAddLeftInvariant_eq_smul μ volume
  have hp := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume
  refine ⟨_, hp, ?_⟩
  intro T c d A B ht hc hd ha hb
  unfold μ at he
  rw [he, Measure.restrict_smul, integral_smul_nnreal_measure]
  apply mul_le_mul_of_nonneg_left (log_box k l ht hc hd ha hb)
  exact hp.le
end Matrices
