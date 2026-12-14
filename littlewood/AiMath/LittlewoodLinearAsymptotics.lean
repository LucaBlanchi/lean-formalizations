module

public import AiMath.LittlewoodLinearFactors
public import AiMath.LittlewoodCyclotomicPolynomialTail

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen Filter Asymptotics
open scoped Classical

/-- The uniform parity-sensitive form of the linear-factor estimate. -/
theorem balancedSignMass_error (m : ℕ) (hm : 1≤m) :
    |balancedSignMass m-(if 2 ∣ m then Real.sqrt (2/(Real.pi*(m:ℝ))) else 0)|≤
      2/((m:ℝ)*Real.sqrt (m:ℝ)) := by
  by_cases heven : Even m
  · have hdiv : 2 ∣ m := even_iff_two_dvd.mp heven
    obtain ⟨r,hr⟩ := heven
    have he : m=2*r := by omega
    have hr1 : 1≤r := by omega
    have hrR : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
    have hmR : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
    have hmcast : (m:ℝ)=2*(r:ℝ) := by exact_mod_cast he
    have hπ : 0<Real.pi*(r:ℝ) := mul_pos Real.pi_pos hrR
    have hroot : Real.sqrt (2/(Real.pi*(m:ℝ)))=1/Real.sqrt (Real.pi*(r:ℝ)) := by
      have heq : 2/(Real.pi*(m:ℝ))=1/(Real.pi*(r:ℝ)) := by rw [hmcast]; field_simp
      rw [heq,Real.sqrt_div (by norm_num : (0:ℝ)≤1),Real.sqrt_one]
    have hs : Real.sqrt (m:ℝ)≤2*Real.sqrt (Real.pi*(r:ℝ)) := by
      have hm2 := Real.sq_sqrt hmR.le
      have hr2 := Real.sq_sqrt hπ.le
      have hp := Real.two_le_pi
      nlinarith [Real.sqrt_nonneg (m:ℝ),Real.sqrt_nonneg (Real.pi*(r:ℝ))]
    have ha : 1/Real.sqrt (Real.pi*(r:ℝ))≤2/Real.sqrt (m:ℝ) := by
      apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hπ) (Real.sqrt_pos.mpr hmR)).mpr
      simpa only [one_mul] using hs
    rw [if_pos hdiv,hroot,he,balancedSignMass_two_mul]
    calc
      _ ≤ (1/Real.sqrt (Real.pi*(r:ℝ)))/(2*(r:ℝ)+1) := centralBinomialMass_abs_sub_sqrt_le hr1
      _ = (1/Real.sqrt (Real.pi*(r:ℝ)))/((m:ℝ)+1) := by rw [hmcast]
      _ ≤ (2/Real.sqrt (m:ℝ))/((m:ℝ)+1) := div_le_div_of_nonneg_right ha (by positivity)
      _ ≤ (2/Real.sqrt (m:ℝ))/(m:ℝ) := div_le_div_of_nonneg_left (by positivity) hmR (by linarith)
      _ = 2/(((2*r:ℕ):ℝ)*Real.sqrt ((2*r:ℕ):ℝ)) := by rw [← he]; ring
  · have hdiv : ¬2 ∣ m := fun h => heven (even_iff_two_dvd.mpr h)
    rw [balancedSignMass,if_neg heven,if_neg hdiv]
    simp only [sub_zero,abs_zero]
    positivity

/-- The power in the remainder of (4.2), including every degree and its
arithmetic indicator, is now verified as a single asymptotic statement. -/
theorem signProbability_cyclotomic_one_asymptotic :
    (fun n : ℕ => signProbability n (fun p => cyclotomic 1 ℤ ∣ p)-
      (if 2 ∣ n+1 then Real.sqrt (2/(Real.pi*((n+1:ℕ):ℝ))) else 0))=O[atTop]
      (fun n : ℕ => ((n+1:ℕ):ℝ)^(-(3:ℝ)/2)) := by
  refine isBigO_iff.mpr ⟨2,Filter.Eventually.of_forall (fun n => ?_)⟩
  have he := inv_sqrt_pow_eq_rpow (n+1) 3 (by omega)
  norm_num only [Nat.cast_ofNat] at he
  have hp : (Real.sqrt ((n+1:ℕ):ℝ))^3=((n+1:ℕ):ℝ)*Real.sqrt ((n+1:ℕ):ℝ) := by
    rw [show 3=2+1 by rfl,pow_succ,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hg : (0:ℝ)≤((n+1:ℕ):ℝ)^(-(3:ℝ)/2) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  simp only [Real.norm_eq_abs,abs_of_nonneg hg,signProbability_cyclotomic_one]
  calc
    _ ≤ 2/(((n+1:ℕ):ℝ)*Real.sqrt ((n+1:ℕ):ℝ)) := balancedSignMass_error (n+1) (by omega)
    _ = _ := by rw [← hp,neg_div,← he]; ring

theorem signProbability_cyclotomic_two_asymptotic :
    (fun n : ℕ => signProbability n (fun p => cyclotomic 2 ℤ ∣ p)-
      (if 2 ∣ n+1 then Real.sqrt (2/(Real.pi*((n+1:ℕ):ℝ))) else 0))=O[atTop]
      (fun n : ℕ => ((n+1:ℕ):ℝ)^(-(3:ℝ)/2)) := by
  simpa only [signProbability_cyclotomic_two,signProbability_cyclotomic_one] using
    signProbability_cyclotomic_one_asymptotic

#print axioms signProbability_cyclotomic_one_asymptotic
#print axioms signProbability_cyclotomic_two_asymptotic
end AiMath.Littlewood
