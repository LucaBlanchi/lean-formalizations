module

public import Matrices.FlagLogMeasure
public import Matrices.ReducedLogGap

@[expose] public section


namespace Matrices
open Real MeasureTheory
open scoped ENNReal
noncomputable section

variable {r : ℕ}

def flagLogRegion (d : Fin r → ℕ) (T B D : ℝ) : Set (∀ i, Fin (d i+1) → ℝ) :=
  {t | |∑ i, ∑ j, t i j| ≤ D ∧ (∀ i j, |t i j| ≤ B * log T) ∧
    ∀ i (a b : Fin (d i+1)), a.val+1=b.val → sqrt 3/2*exp (t i a) ≤ exp (t i b)}

theorem flagLogRegion_measurable (d : Fin r → ℕ) (T B D : ℝ) :
    MeasurableSet (flagLogRegion d T B D) := by
  unfold flagLogRegion
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (measurableSet_le (by fun_prop) (by fun_prop)).inter
    ((MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le (by fun_prop) (by fun_prop)).inter ?_)
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) (by fun_prop)

def flagGapWeight (d : Fin r → ℕ) (T : ℝ) (t : ∀ i, Fin (d i+1) → ℝ) :=
  ∏ i, ENNReal.ofReal (gapWeight T (gapCoordinates (d i) (t i)).2)

private theorem flag_log_box_subset (d : Fin (r+1) → ℕ) (T B D : ℝ) (ht : 1 ≤ T) (hb : 0 ≤ B) :
    let b := ((∑ i, (d i+1 : ℕ)) : ℝ) * B
    flagLogRegion d T B D ⊆ flagCoordinates d ⁻¹'
      ((Set.Icc (-D) D ×ˢ Set.univ.pi (fun _ : Fin r => Set.Icc (-(b*log T)) (b*log T)))
        ×ˢ Set.univ.pi (fun i => gapBox (d i) T (log 2) (2*B))) := by
  intro b t ht'
  obtain ⟨hd,hx,hg⟩ := ht'
  refine ⟨⟨abs_le.mp hd, ?_⟩, ?_⟩
  · intro j _
    change (∑ i, t j.succ i) ∈ Set.Icc _ _
    apply abs_le.mp
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => hx j.succ i)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, ← mul_assoc]
    have hn : d j.succ+1 ≤ ∑ i, (d i+1 : ℕ) :=
      Finset.single_le_sum (f := fun i => d i+1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hb) (log_nonneg ht)
  · intro i _ j _
    change t i j.succ - t i j.castSucc ∈ Set.Icc _ _
    refine ⟨reduced_log_gap _ _ (hg i _ _ rfl), ?_⟩
    linarith [(abs_le.mp (hx i j.succ)).2, (abs_le.mp (hx i j.castSucc)).1]

theorem flag_log_region_bound (d : Fin (r+1) → ℕ) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 1 ≤ T →
    (∫⁻ t in flagLogRegion d T B D, flagGapWeight d T t) ≤ ENNReal.ofReal (C * (log T)^r) := by
  obtain ⟨K,hK,hl⟩ := flag_log_measure d
  let b := ((∑ i, (d i+1 : ℕ)) : ℝ) * B
  have hb : 0 ≤ b := by unfold b; positivity
  have hc : 0 ≤ log 2 := log_nonneg (by norm_num)
  refine ⟨K * (2*D*(2*b)^r*(log 2+2*B+exp (log 2))^(∑ i, d i)) + 1, by positivity, ?_⟩
  intro T ht
  let s := (Set.Icc (-D) D ×ˢ Set.univ.pi (fun _ : Fin r => Set.Icc (-(b*log T)) (b*log T)))
        ×ˢ Set.univ.pi (fun i => gapBox (d i) T (log 2) (2*B))
  have hs : IsCompact s := (isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)).prod
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  let f := fun p : (ℝ × (Fin r → ℝ)) × ((i : Fin (r+1)) → Fin (d i) → ℝ) =>
    ∏ i, gapWeight T (p.2 i)
  have hf : Continuous f := by
    unfold f
    exact continuous_finsetProd _ fun i _ =>
      (continuous_gapWeight _ T).comp ((continuous_apply i).comp continuous_snd)
  have hfm : Measurable (fun p => ENNReal.ofReal (f p)) := hf.measurable.ennreal_ofReal
  let μ := volume.map (flagCoordinates d)
  have : μ.IsAddHaarMeasure := Measure.MapLinearEquiv.isAddHaarMeasure volume (flagCoordinates d)
  have hi : IntegrableOn f s μ := hf.continuousOn.integrableOn_compact hs
  have hn : 0 ≤ᵐ[μ.restrict s] f :=
    Filter.Eventually.of_forall fun _ => Finset.prod_nonneg fun _ _ => gapWeight_nonneg _ _
  have hm : Measurable (flagCoordinates d) :=
    (flagCoordinates d).toLinearMap.continuous_of_finiteDimensional.measurable
  have he (t : ∀ i, Fin (d i+1) → ℝ) :
      flagGapWeight d T t = ENNReal.ofReal (f (flagCoordinates d t)) :=
    (ENNReal.ofReal_prod_of_nonneg (fun _ _ => gapWeight_nonneg _ _)).symm
  simp_rw [he]
  refine (lintegral_mono_set (flag_log_box_subset d T B D ht hB)).trans ?_
  refine (le_of_eq (setLIntegral_map (μ := volume) hs.measurableSet hfm hm).symm).trans ?_
  refine (le_of_eq (ofReal_integral_eq_lintegral_ofReal hi hn).symm).trans ?_
  apply ENNReal.ofReal_le_ofReal
  refine (hl ht hc (by positivity : 0 ≤ 2*B) hD hb).trans ?_
  rw [← mul_assoc K _ ((log T)^r), add_mul (K * _) 1, one_mul]
  exact le_add_of_nonneg_right (pow_nonneg (log_nonneg ht) _)

end
end Matrices
