module

public import AiMath.LittlewoodPrimeCollisionProbability
public import AiMath.LittlewoodPrimeOrderNecessity

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

/-- Prime orders incompatible with the coefficient count are impossible,
not merely events of small probability. -/
theorem signProbability_prime_eq_zero {ell N : ℕ} (hp : ell.Prime)
    (hdiv : ¬ell ∣ N+1) : signProbability N (fun p => cyclotomic ell ℤ ∣ p)=0 := by
  rw [← uniformProbability_fullSign_divisor]
  have he : (fun w : Fin (N+1) → Bool => cyclotomic ell ℤ ∣ fullSignPolynomial w)=(fun _ => False) := by
    funext w
    apply propext
    exact ⟨fun hd => hdiv (prime_order_dvd_coefficient_count hp w hd),False.elim⟩
  rw [he,uniformProbability_false]

/-- Exact, parity-sensitive prime-divisor formula on every native degree.
The collision asymptotic (4.3) remains a separate analytic theorem. -/
theorem signProbability_prime_formula {ell : ℕ} (hp : ell.Prime) (N : ℕ) :
    signProbability N (fun p => cyclotomic ell ℤ ∣ p)=
      if ell ∣ N+1 then primeCollisionMass ell ((N+1)/ell) else 0 := by
  by_cases hd : ell ∣ N+1
  · rw [if_pos hd]
    have he : ell*((N+1)/ell)=N+1 := Nat.mul_div_cancel' hd
    have hm : 1≤(N+1)/ell := by
      apply Nat.one_le_iff_ne_zero.mpr
      intro hz
      rw [hz,mul_zero] at he
      omega
    have h := signProbability_prime_collision hp hm
    simpa only [he,Nat.add_sub_cancel] using h
  · rw [if_neg hd,signProbability_prime_eq_zero hp hd]

#print axioms signProbability_prime_formula
end AiMath.Littlewood
