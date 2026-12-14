module

public import AiMath.LittlewoodTwicePrimeSymmetry

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen Filter Asymptotics
open scoped Classical

theorem primeDivisorLeadingTerm_three (n : ℕ) :
    primeDivisorLeadingTerm 3 n=
      if 3 ∣ n+1 then 2*Real.sqrt 3/(Real.pi*((n+1:ℕ):ℝ)) else 0 := by
  by_cases hd : 3 ∣ n+1
  · simp only [primeDivisorLeadingTerm,if_pos hd]
    norm_num
    field_simp <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  · simp only [primeDivisorLeadingTerm,if_neg hd]

/-- The Phi_3 contribution in §4, with the coefficient count n+1 and the
necessary divisibility by three visible in the main term. -/
theorem signProbability_cyclotomic_three_asymptotic :
    (fun n : ℕ => signProbability n (fun p => cyclotomic 3 ℤ ∣ p)-
      (if 3 ∣ n+1 then 2*Real.sqrt 3/(Real.pi*((n+1:ℕ):ℝ)) else 0))=O[atTop]
      (fun n : ℕ => ((n+1:ℕ):ℝ)^(-(2:ℝ))) := by
  have h := signProbability_prime_asymptotic (by decide : Nat.Prime 3)
  simpa only [primeDivisorLeadingTerm_three,
    show -((3-1:ℕ):ℝ)/2-1= -(2:ℝ) by norm_num] using h

theorem signProbability_six_eq_three (n : ℕ) :
    signProbability n (fun p => cyclotomic 6 ℤ ∣ p)=
      signProbability n (fun p => cyclotomic 3 ℤ ∣ p) := by
  simpa only [show 2*3=6 by rfl] using
    signProbability_twice_prime_eq (by decide : Nat.Prime 3) (by decide : Odd 3) n

theorem signProbability_cyclotomic_six_asymptotic :
    (fun n : ℕ => signProbability n (fun p => cyclotomic 6 ℤ ∣ p)-
      (if 3 ∣ n+1 then 2*Real.sqrt 3/(Real.pi*((n+1:ℕ):ℝ)) else 0))=O[atTop]
      (fun n : ℕ => ((n+1:ℕ):ℝ)^(-(2:ℝ))) := by
  simpa only [signProbability_six_eq_three] using signProbability_cyclotomic_three_asymptotic

#print axioms signProbability_cyclotomic_three_asymptotic
#print axioms signProbability_cyclotomic_six_asymptotic
end AiMath.Littlewood
