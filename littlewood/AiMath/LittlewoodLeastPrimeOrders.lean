module

public import AiMath.LittlewoodOddCyclotomicOrders
public import AiMath.LittlewoodLeastPrimeTotient
public import AiMath.LittlewoodFiniteCyclotomicReduction

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

/-- The two principal orders have degree ell-1; all other admissible orders
have degree at least ell+1 on the prescribed arithmetic subsequence. -/
theorem sign_cyclotomic_least_prime_classification {n ell k : ℕ} (hp : ell.Prime) (hell : Odd ell)
    (hn : Odd (n+1)) (hmin : (n+1).minFac=ell) (hk : 0<k)
    (w : Fin n → Bool) (hd : cyclotomic k ℤ ∣ signPolynomial w) :
    k=ell ∨ k=2*ell ∨ ell+1≤k.totient := by
  let v : Fin (n+1) → Bool := Fin.snoc w false
  have hv : fullSignPolynomial v=signPolynomial w := by
    simpa [v,sign] using fullSignPolynomial_normalized false w
  have hfull : cyclotomic k ℤ ∣ fullSignPolynomial v := by rwa [hv]
  obtain ⟨u,hu1,hu,hudvd,hcases,hφ⟩ := fullSign_cyclotomic_odd_order_classification hn hk v hfull
  rcases least_prime_totient_gap hp hell hmin hu hu1 hudvd with heq | hgap
  · subst u
    rcases hcases with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (by rwa [hφ]))

/-- At the cutoff ell+1 the finite union consists of precisely the two
principal orders, as an equality of events on every native sign sample. -/
theorem low_degree_least_prime_iff {n ell : ℕ} (hp : ell.Prime) (hell : Odd ell)
    (hn : Odd (n+1)) (hmin : (n+1).minFac=ell) (w : Fin n → Bool) :
    HasLowDegreeCyclotomicDivisor (ell+1) (signPolynomial w) ↔
      cyclotomic ell ℤ ∣ signPolynomial w ∨ cyclotomic (2*ell) ℤ ∣ signPolynomial w := by
  constructor
  · rintro ⟨k,hk,hdeg,hd⟩
    rcases sign_cyclotomic_least_prime_classification hp hell hn hmin hk w hd with h | h | h
    · left; rwa [← h]
    · right; rwa [← h]
    · omega
  · intro hd
    have hdeg : ell.totient<ell+1 := by rw [Nat.totient_prime hp]; omega
    rcases hd with hd | hd
    · exact ⟨ell,hp.pos,hdeg,hd⟩
    · refine ⟨2*ell,by have := hp.pos; omega,?_,hd⟩
      rwa [Nat.totient_two_mul_of_odd hell]

#print axioms low_degree_least_prime_iff
end AiMath.Littlewood
