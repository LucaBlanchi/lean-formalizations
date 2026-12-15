module

public import Matrices.LogMeasure

@[expose] public section


open MeasureTheory Real
open scoped ENNReal
namespace Matrices
noncomputable section

def logRegion (k l : ℕ) (T B D c : ℝ) :
    Set ((Fin (k+1) → ℝ) × (Fin (l+1) → ℝ)) :=
  {p | |(∑ i, p.1 i) + ∑ j, p.2 j| ≤ D ∧
    (∀ i, |p.1 i| ≤ B * log T) ∧ (∀ j, |p.2 j| ≤ B * log T) ∧
    (∀ i : Fin k, -c ≤ p.1 i.succ - p.1 i.castSucc) ∧
    (∀ j : Fin l, -c ≤ p.2 j.succ - p.2 j.castSucc)}

theorem logRegion_measurable (k l : ℕ) (T B D c : ℝ) :
    MeasurableSet (logRegion k l T B D c) := by
  unfold logRegion
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (measurableSet_le (by fun_prop) (by fun_prop)).inter
    ((MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) (by fun_prop)).inter
      ((MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) (by fun_prop)).inter
        ((MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) (by fun_prop)).inter
          (MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) (by fun_prop)))))

private theorem gap_mem {n : ℕ} {x : Fin (n+1) → ℝ} {T B c : ℝ}
    (hx : ∀ i, |x i| ≤ B * log T)
    (hg : ∀ i : Fin n, -c ≤ x i.succ - x i.castSucc) :
    (gapCoordinates n x).2 ∈ gapBox n T c (2*B) := by
  intro i _
  refine ⟨hg i, ?_⟩
  rw [gapCoordinates_gap]
  linarith [(abs_le.mp (hx i.succ)).2, (abs_le.mp (hx i.castSucc)).1]

theorem continuous_gapWeight (n : ℕ) (T : ℝ) :
    Continuous (gapWeight (n := n) T) := by
  unfold gapWeight
  fun_prop

theorem gapWeight_nonneg {n : ℕ} (T : ℝ) (x : Fin n → ℝ) : 0 ≤ gapWeight T x :=
  Finset.prod_nonneg fun _ _ => (exp_pos _).le.trans (le_max_right ..)

/-- Both internal gap integrals are bounded uniformly. Only the free block
determinant has a logarithmic range. -/
theorem logRegion_bound (k l : ℕ) {B D c : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 1 ≤ T →
    (∫⁻ p in logRegion k l T B D c,
      ENNReal.ofReal (gapWeight T (gapCoordinates k p.1).2) *
      ENNReal.ofReal (gapWeight T (gapCoordinates l p.2).2)) ≤ ENNReal.ofReal (C * log T) := by
  obtain ⟨K,hK,hl⟩ := log_measure k l
  let b := ((k+1 : ℕ) : ℝ) * B
  have hb : 0 ≤ b := by unfold b; positivity
  refine ⟨K * (4*D*b*(c+2*B+exp c)^(k+l)) + 1, by positivity, ?_⟩
  intro T hT
  let s := (Set.Icc (-D) D ×ˢ Set.Icc (-(b*log T)) (b*log T)) ×ˢ
    (gapBox k T c (2*B) ×ˢ gapBox l T c (2*B))
  have hs : IsCompact s := (isCompact_Icc.prod isCompact_Icc).prod
    ((isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc))
  have hsub : logRegion k l T B D c ⊆ twoBlocks k l ⁻¹' s := by
    rintro p ⟨hd,hx,hy,hg,hh⟩
    refine ⟨⟨abs_le.mp hd, abs_le.mp ?_⟩, gap_mem hx hg, gap_mem hy hh⟩
    change |∑ i, p.1 i| ≤ b * log T
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => hx i)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, ← mul_assoc]
  let f := fun p : (ℝ × ℝ) × (Fin k → ℝ) × (Fin l → ℝ) =>
    gapWeight T p.2.1 * gapWeight T p.2.2
  have hf : Continuous f :=
    ((continuous_gapWeight k T).comp continuous_snd.fst).mul
      ((continuous_gapWeight l T).comp continuous_snd.snd)
  have hfm : Measurable (fun p => ENNReal.ofReal (f p)) := hf.measurable.ennreal_ofReal
  let μ := volume.map (twoBlocks k l)
  have : (volume : Measure ((Fin (k+1) → ℝ) × (Fin (l+1) → ℝ))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
  have : μ.IsAddHaarMeasure := Measure.MapLinearEquiv.isAddHaarMeasure volume (twoBlocks k l)
  have hi : IntegrableOn f s μ := hf.continuousOn.integrableOn_compact hs
  have hn : 0 ≤ᵐ[μ.restrict s] f :=
    Filter.Eventually.of_forall fun _ => mul_nonneg (gapWeight_nonneg _ _) (gapWeight_nonneg _ _)
  simp_rw [← ENNReal.ofReal_mul (gapWeight_nonneg _ _)]
  refine (lintegral_mono_set hsub).trans ?_
  have hm : Measurable (twoBlocks k l) :=
    (twoBlocks k l).toLinearMap.continuous_of_finiteDimensional.measurable
  refine (le_of_eq (setLIntegral_map (μ := volume) hs.measurableSet hfm hm).symm).trans ?_
  refine (le_of_eq (ofReal_integral_eq_lintegral_ofReal hi hn).symm).trans ?_
  apply ENNReal.ofReal_le_ofReal
  refine (hl hT hc (by positivity : 0 ≤ 2*B) hD hb).trans ?_
  rw [← mul_assoc K _ (log T), add_mul (K * _) 1, one_mul]
  exact le_add_of_nonneg_right (log_nonneg hT)

end
end Matrices
