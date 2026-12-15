module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section


namespace Matrices
open MeasureTheory Set Real Finset
noncomputable section

/-- A power tail with exponent greater than one controls the first moment. -/
theorem finite_tail_moment {I : Type} [Fintype I] (f : I → ℝ) {a C : ℝ}
    (ha : 1 < a)
    (htail : ∀ t : ℝ, 1 ≤ t → ((Finset.univ.filter (fun i => t < f i)).card:ℝ) ≤ C*t^(-a)) :
    ∑ i, f i ≤ (Fintype.card I:ℝ) + C/(a-1) := by
  classical
  let g (i : I) := (Ioo (1:ℝ) (f i)).indicator (fun _ : ℝ => (1:ℝ))
  have hg (i : I) : Integrable (g i) := by
    apply (integrableOn_const (by simp : volume (Ioo (1:ℝ) (f i)) ≠ ⊤)).integrable_indicator measurableSet_Ioo
  have hgi (i : I) : ∫ t : ℝ in Ioi 1, g i t = max (f i - 1) 0 := by
    dsimp only [g]
    rw [integral_indicator_const _ measurableSet_Ioo,measureReal_restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self,smul_eq_mul,mul_one,volume_real_Ioo]
  have hsum : ∑ i, f i ≤ (Fintype.card I:ℝ) + ∫ t : ℝ in Ioi 1, ∑ i,g i t := by
    rw [integral_finsetSum _ (fun i _ => (hg i).integrableOn)]
    have hb := sum_le_sum (s := univ) (fun i _ => show f i ≤ 1 + max (f i-1) 0 by
      linarith [le_max_left (f i-1) 0])
    simpa only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,hgi] using hb
  have hp := integrableOn_Ioi_rpow_of_lt (by linarith : -a < -1) (by norm_num : (0:ℝ)<1)
  have hbound : (∫ t : ℝ in Ioi 1, ∑ i,g i t) ≤ ∫ t : ℝ in Ioi 1, C*t^(-a) := by
    apply integral_mono_ae (integrable_finsetSum _ (fun i _ => (hg i).integrableOn)) (hp.const_mul C)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 1 < t := ht
    have he : (∑ i,g i t) = ((univ.filter (fun i => t < f i)).card:ℝ) := by
      simp only [g,Set.indicator_apply,Set.mem_Ioo,ht',true_and]
      simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    rw [he]
    exact htail t ht.le
  have he : (∫ t : ℝ in Ioi 1, C*t^(-a)) = C/(a-1) := by
    rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith : -a < -1) (by norm_num : (0:ℝ)<1),one_rpow]
    rw [show -a+1= -(a-1) by ring,div_neg,neg_div,neg_neg]
    ring
  exact hsum.trans (add_le_add_right (hbound.trans_eq he) _)

end
end Matrices
