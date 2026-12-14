module

public import AiMath.LittlewoodSignSumMGF
public import AiMath.LittlewoodFiniteChernoff
public import OdlyzkoPoonen.Probability.FiniteEvents

@[expose] public section

namespace AiMath.Littlewood
open OdlyzkoPoonen
open scoped Classical

theorem wordRealSignSum_abs_tail {m : ℕ} (hm : 0<m) {t : ℝ} (ht : 0≤t) :
    uniformProbability (fun w : Fin m → Bool => t≤|wordRealSignSum w|)≤
      2*Real.exp (-t^2/(2*(m:ℝ))) := by
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  have hpos := finite_gaussian_chernoff (@wordRealSignSum m) hmR
    (wordRealSignSum_mgf_bound m) ht
  have hneg := finite_gaussian_chernoff (fun w : Fin m → Bool => -wordRealSignSum w) hmR
    (by
      intro u
      simpa only [mul_neg,neg_mul,neg_sq] using wordRealSignSum_mgf_bound m (-u)) ht
  simp_rw [le_abs]
  apply (uniformProbability_or_le_add _ _).trans
  linarith

/-- The literal cutoff used in the pointwise binomial approximation. -/
theorem wordRealSignSum_cutoff_tail {m : ℕ} (hm : 0<m) :
    uniformProbability (fun w : Fin m → Bool => (m:ℝ)^(9/16:ℝ)≤|wordRealSignSum w|)≤
      2*Real.exp (-((m:ℝ)^(1/8:ℝ))/2) := by
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  have hsq : ((m:ℝ)^(9/16:ℝ))^2=(m:ℝ)^(9/8:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hmR.le]
    norm_num
  have hprod : (m:ℝ)^(1/8:ℝ)*(m:ℝ)=(m:ℝ)^(9/8:ℝ) := by
    calc
      _ = (m:ℝ)^(1/8:ℝ)*(m:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hmR]; norm_num
  have he : -((m:ℝ)^(9/16:ℝ))^2/(2*(m:ℝ))=-((m:ℝ)^(1/8:ℝ))/2 := by
    rw [hsq,← hprod]
    field_simp <;> ring
  have hh := wordRealSignSum_abs_tail hm (Real.rpow_nonneg hmR.le (9/16:ℝ))
  rw [he] at hh
  exact hh

#print axioms wordRealSignSum_cutoff_tail
end AiMath.Littlewood
