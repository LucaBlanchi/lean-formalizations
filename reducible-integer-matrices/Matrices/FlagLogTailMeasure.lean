module

public import Matrices.FlagLogTailIntegral
public import Matrices.FlagLogs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section


open MeasureTheory Real
namespace Matrices

theorem flag_log_tail_measure {n : ℕ} (d : Fin (n+1) → ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : Σ i, Fin (d i)) {T c D A B a : ℝ}, 1 ≤ T → 0 ≤ c → 0 ≤ D → 0 ≤ A → 0 ≤ B → 0 ≤ a →
    (∫ p in (Set.Icc (-A) A ×ˢ Set.univ.pi (fun _ : Fin n => Set.Icc (-(B*log T)) (B*log T)))
        ×ˢ flagGapTailBox d T c D a j,
        ∏ i, gapWeight T (p.2 i) ∂(volume.map (flagCoordinates d))) ≤
      C * (2*A*(2*B)^n*((D*log T*T⁻¹+exp (-a))*(c+D+exp c)^((∑ i, d i)-1))*(log T)^n) := by
  have : (volume : Measure (ℝ × (Fin n → ℝ))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
  have : (volume : Measure ((ℝ × (Fin n → ℝ)) × ((i : Fin (n+1)) → Fin (d i) → ℝ))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
  let μ := volume.map (flagCoordinates d)
  have : μ.IsAddHaarMeasure := Measure.MapLinearEquiv.isAddHaarMeasure volume (flagCoordinates d)
  have he := Measure.isAddLeftInvariant_eq_smul μ volume
  have hp := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume
  refine ⟨_, hp, ?_⟩
  intro j T c D A B a ht hc hd hA hb ha
  unfold μ at he
  rw [he, Measure.restrict_smul, integral_smul_nnreal_measure]
  exact mul_le_mul_of_nonneg_left (flag_log_tail_integral d j ht hc hd hA hb ha) hp.le

end Matrices
