module

public import Matrices.FlagLogTailRegion

@[expose] public section


namespace Matrices
open Real MeasureTheory
open scoped ENNReal
noncomputable section
variable {r : ℕ}

def flagSmallGaps (d : Fin r → ℕ) (a : ℝ) : Set (∀ i,Fin (d i+1) → ℝ) :=
  {t | ∀ j : Σ i,Fin (d i),t j.1 j.2.succ-t j.1 j.2.castSucc ≤ a}

theorem flagSmallGaps_measurable (d : Fin r → ℕ) (a : ℝ) : MeasurableSet (flagSmallGaps d a) := by
  unfold flagSmallGaps
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) measurable_const

theorem flagLogTailRegion_measurable (d : Fin r → ℕ) (T B D a : ℝ) (j : Σ i,Fin (d i)) :
    MeasurableSet (flagLogTailRegion d T B D a j) := by
  exact (flagLogRegion_measurable ..).inter (measurableSet_le measurable_const (by fun_prop))

theorem flag_log_bad_region_bound (d : Fin (r+1) → ℕ) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T a : ℝ}, 1 ≤ T → 0 ≤ a →
      (∫⁻ t in flagLogRegion d T B D \ flagSmallGaps d a,flagGapWeight d T t) ≤
      ENNReal.ofReal (C * ((2*B)*log T*T⁻¹+exp (-a)) * (log T)^r) := by
  classical
  obtain ⟨C,hC,h⟩ := flag_log_tail_region_bound d hB hD
  let N := ∑ i,d i
  refine ⟨(N:ℝ)*C+1,by positivity,?_⟩
  intro T a ht ha
  have hlog := log_nonneg ht
  have hp : 0 ≤ (2*B)*log T*T⁻¹+exp (-a) := by positivity
  have hs : flagLogRegion d T B D \ flagSmallGaps d a ⊆
      ⋃ j : Σ i,Fin (d i),flagLogTailRegion d T B D a j := by
    intro t ht'
    have hn : ¬ ∀ j : Σ i,Fin (d i),t j.1 j.2.succ-t j.1 j.2.castSucc ≤ a := ht'.2
    obtain ⟨j,hj⟩ := not_forall.mp hn
    exact Set.mem_iUnion.mpr ⟨j,ht'.1,le_of_lt (lt_of_not_ge hj)⟩
  refine (lintegral_mono_set hs).trans ((lintegral_iUnion_le _ _).trans ?_)
  rw [tsum_fintype]
  refine (Finset.sum_le_sum (fun j _ => h j ht ha)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
  apply ENNReal.ofReal_le_ofReal
  dsimp only [N]
  calc
    _ = ((∑ i,d i:ℕ):ℝ)*C*((2*B)*log T*T⁻¹+exp (-a))*(log T)^r := by ring
    _ ≤ _ := by
      rw [add_mul,one_mul,add_mul]
      exact le_add_of_nonneg_right (mul_nonneg hp (pow_nonneg hlog _))

end
end Matrices
