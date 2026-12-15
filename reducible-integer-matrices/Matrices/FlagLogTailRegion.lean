module

public import Matrices.FlagLogRegion
public import Matrices.FlagLogTailMeasure

@[expose] public section


namespace Matrices
open Real MeasureTheory
open scoped ENNReal
noncomputable section
variable {r : ℕ}

def flagLogTailRegion (d : Fin r → ℕ) (T B D a : ℝ) (j : Σ i,Fin (d i)) :=
  flagLogRegion d T B D ∩ {t | a ≤ t j.1 j.2.succ - t j.1 j.2.castSucc}

private theorem flag_log_tail_box_subset (d : Fin (r+1) → ℕ) (j₀ : Σ i,Fin (d i)) (T B D a : ℝ) (ht : 1 ≤ T) (hb : 0 ≤ B) :
    let b := ((∑ i, (d i+1 : ℕ)) : ℝ) * B
    flagLogTailRegion d T B D a j₀ ⊆ flagCoordinates d ⁻¹'
      ((Set.Icc (-D) D ×ˢ Set.univ.pi (fun _ : Fin r => Set.Icc (-(b*log T)) (b*log T)))
        ×ˢ flagGapTailBox d T (log 2) (2*B) a j₀) := by
  intro b t ht'
  obtain ⟨⟨hd,hx,hg⟩,hcut⟩ := ht'
  change a ≤ t j₀.1 j₀.2.succ - t j₀.1 j₀.2.castSucc at hcut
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
    refine ⟨?_, ?_⟩
    · by_cases he : (⟨i,j⟩ : Σ i,Fin (d i)) = j₀
      · rw [ite_eq_left he]
        cases he
        exact hcut
      · rw [ite_eq_right he]
        exact reduced_log_gap _ _ (hg i _ _ rfl)
    · linarith [(abs_le.mp (hx i j.succ)).2, (abs_le.mp (hx i j.castSucc)).1]

theorem flag_log_tail_region_bound (d : Fin (r+1) → ℕ) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j₀ : Σ i,Fin (d i)) {T a : ℝ}, 1 ≤ T → 0 ≤ a →
    (∫⁻ t in flagLogTailRegion d T B D a j₀, flagGapWeight d T t) ≤
      ENNReal.ofReal (C * ((2*B)*log T*T⁻¹+exp (-a)) * (log T)^r) := by
  obtain ⟨K,hK,hl⟩ := flag_log_tail_measure d
  let b := ((∑ i, (d i+1 : ℕ)) : ℝ) * B
  have hb : 0 ≤ b := by unfold b; positivity
  have hc : 0 ≤ log 2 := log_nonneg (by norm_num)
  refine ⟨K * (2*D*(2*b)^r*(log 2+2*B+exp (log 2))^((∑ i, d i)-1)) + 1, by positivity, ?_⟩
  intro j₀ T a ht ha
  let s := (Set.Icc (-D) D ×ˢ Set.univ.pi (fun _ : Fin r => Set.Icc (-(b*log T)) (b*log T)))
        ×ˢ flagGapTailBox d T (log 2) (2*B) a j₀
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
  refine (lintegral_mono_set (flag_log_tail_box_subset d j₀ T B D a ht hB)).trans ?_
  refine (le_of_eq (setLIntegral_map (μ := volume) hs.measurableSet hfm hm).symm).trans ?_
  refine (le_of_eq (ofReal_integral_eq_lintegral_ofReal hi hn).symm).trans ?_
  apply ENNReal.ofReal_le_ofReal
  refine (hl j₀ ht hc (by positivity : 0 ≤ 2*B) hD hb ha).trans ?_
  have hlog := log_nonneg ht
  have hp : 0 ≤ (2*B)*log T*T⁻¹+exp (-a) := by positivity
  calc
    _ = (K*(2*D*(2*b)^r*(log 2+2*B+exp (log 2))^((∑ i,d i)-1))) *
        ((2*B)*log T*T⁻¹+exp (-a)) * (log T)^r := by ring
    _ ≤ _ := by
      rw [add_mul,one_mul,add_mul]
      exact le_add_of_nonneg_right (mul_nonneg hp (pow_nonneg (log_nonneg ht) _))

end
end Matrices
