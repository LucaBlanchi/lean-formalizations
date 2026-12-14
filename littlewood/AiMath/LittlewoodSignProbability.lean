module

public import AiMath.LittlewoodPeriodicDivisor
public import AiMath.LittlewoodCyclotomicTail

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

/-- The probability law of the manuscript's monic sign polynomial. -/
noncomputable def signProbability (N : ℕ) (E : ℤ[X] → Prop) : ℝ :=
  uniformProbability (fun v : Fin N → Bool => E (signPolynomial v))

theorem signProbability_nonneg (N : ℕ) (E : ℤ[X] → Prop) : 0≤signProbability N E :=
  uniformProbability_nonneg _

theorem signProbability_or_le_add (N : ℕ) (E F : ℤ[X] → Prop) :
    signProbability N (fun p => E p ∨ F p)≤signProbability N E+signProbability N F :=
  uniformProbability_or_le_add _ _

theorem signProbability_cyclotomic_residue_bound {N k : ℕ} (hN : 1≤N) (hk : 0<k) :
    signProbability N (fun p => cyclotomic k ℤ ∣ p)≤
      (4/Real.sqrt ((N:ℝ)/k))^k.totient := by
  simpa only [signProbability,natDegree_cyclotomic] using
    sign_periodic_divisor_bound hN hk (cyclotomic.monic k ℤ) (cyclotomic.dvd_X_pow_sub_one k ℤ)

/-- The estimate also covers divisors whose degree exceeds N: that event is
empty, rather than silently omitted from the order union. -/
theorem signProbability_fixed_divisor_bound (N : ℕ) (f : ℤ[X]) :
    signProbability N (fun p => f ∣ p)≤1/(2:ℝ)^f.natDegree := by
  by_cases hd : f.natDegree≤N
  · have hb := sign_fixed_divisor_probability N f hd
    simpa only [signProbability,div_pow,one_pow] using hb
  · have hempty : signProbability N (fun p => f ∣ p)=0 := by
      change uniformProbability (fun v : Fin N → Bool => f ∣ signPolynomial v)=0
      have he : (fun v : Fin N → Bool => f ∣ signPolynomial v)=(fun _ => False) := by
        funext v
        apply propext
        constructor
        · intro hv
          have h := natDegree_le_of_dvd hv (signPolynomial_monic v).ne_zero
          rw [signPolynomial_natDegree] at h
          exact hd h
        · exact False.elim
      rw [he,uniformProbability_false]
    rw [hempty]
    positivity

#print axioms signProbability_cyclotomic_residue_bound
#print axioms signProbability_fixed_divisor_bound
end AiMath.Littlewood
