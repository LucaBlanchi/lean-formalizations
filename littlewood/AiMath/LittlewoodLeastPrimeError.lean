module

public import AiMath.LittlewoodArithmeticFilters
public import AiMath.LittlewoodLeastPrimeOrders
public import AiMath.LittlewoodCorollary12Odd

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen Filter Asymptotics
open scoped Classical

/-- The two principal orders have total degree 2(ell-1); their intersection
is smaller than the main term by at least one full inverse power. -/
theorem least_prime_intersection_isBigO {ell : ℕ} (hp : ell.Prime) (hell : Odd ell) :
    (fun n : ℕ => signProbability n (fun p => cyclotomic ell ℤ ∣ p ∧ cyclotomic (2*ell) ℤ ∣ p))=O[atTop]
      (fun n : ℕ => ((n+1:ℕ):ℝ)^(-((ell+1:ℕ):ℝ)/2)) := by
  have hne : ell≠2*ell := by have := hp.pos; omega
  have hpos : ∀ k∈({ell,2*ell}:Finset ℕ),0<k := by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> have := hp.pos <;> omega
  have hd : (∑ k∈({ell,2*ell}:Finset ℕ),k.totient)=2*(ell-1) := by
    rw [Finset.sum_insert (show ell∉({2*ell}:Finset ℕ) by simpa using hne),Finset.sum_singleton,
      Nat.totient_two_mul_of_odd hell,Nat.totient_prime hp]
    omega
  have hraw := signProbability_cyclotomic_intersection_isBigO {ell,2*ell} hpos
  have h : (fun n : ℕ => signProbability n (fun p => cyclotomic ell ℤ ∣ p ∧ cyclotomic (2*ell) ℤ ∣ p))=O[atTop]
      (fun n : ℕ => (n:ℝ)^(-((ell-1:ℕ):ℝ))) := by
    convert hraw using 1
    · funext n
      congr 1
      funext p
      apply propext
      simp
    · funext n
      congr 1
      rw [← Nat.cast_sum, hd,Nat.cast_mul,Nat.cast_ofNat]
      ring
  have hell3 : 3≤ell := by have := hp.two_le; obtain ⟨a,ha⟩ := hell; omega
  have he : -((ell-1:ℕ):ℝ)≤-((ell+1:ℕ):ℝ)/2 := by
    rw [Nat.cast_sub hp.pos,Nat.cast_one,Nat.cast_add,Nat.cast_one]
    have heR : (3:ℝ)≤ell := by exact_mod_cast hell3
    linarith
  exact ((h.trans (nat_rpow_isBigO_add_one _)).trans (nat_add_one_rpow_isBigO he))

theorem low_least_prime_probability_eq {n ell : ℕ} (hp : ell.Prime) (hell : Odd ell)
    (hn : Odd (n+1)) (hmin : (n+1).minFac=ell) :
    signProbability n (HasLowDegreeCyclotomicDivisor (ell+1))=
      2*signProbability n (fun p => cyclotomic ell ℤ ∣ p)-
      signProbability n (fun p => cyclotomic ell ℤ ∣ p ∧ cyclotomic (2*ell) ℤ ∣ p) := by
  have he : (fun w : Fin n → Bool => HasLowDegreeCyclotomicDivisor (ell+1) (signPolynomial w))=
      (fun w => cyclotomic ell ℤ ∣ signPolynomial w ∨ cyclotomic (2*ell) ℤ ∣ signPolynomial w) := by
    funext w
    exact propext (low_degree_least_prime_iff hp hell hn hmin w)
  have hu : signProbability n (HasLowDegreeCyclotomicDivisor (ell+1))=
      signProbability n (fun p => cyclotomic ell ℤ ∣ p)+
      signProbability n (fun p => cyclotomic (2*ell) ℤ ∣ p)-
      signProbability n (fun p => cyclotomic ell ℤ ∣ p ∧ cyclotomic (2*ell) ℤ ∣ p) := by
    unfold signProbability
    rw [he,uniformProbability_or_eq_add_sub]
  rw [hu,signProbability_twice_prime_eq hp hell]
  ring

/-- Quantitative assembly before passing to the asymptotic equivalent.
The error is one full power below the asserted leading term. -/
theorem least_prime_reducibility_error {ell : ℕ} (hp : ell.Prime) (hell : Odd ell) :
    (fun n : ℕ => signProbability n ReducibleOverRat-corollary12LeastPrimeTerm ell n)=O[leastPrimeFilter ell]
      (fun n : ℕ => ((n+1:ℕ):ℝ)^(-((ell+1:ℕ):ℝ)/2)) := by
  have hF := leastPrimeFilter_le_atTop ell
  have hstate := eventually_leastPrimeFilter ell
  have hR := ((signProbability_reducible_finite_cyclotomic_approximation (ell+1) (by omega)).trans
    (nat_rpow_isBigO_add_one _)).mono hF
  have hpairs := ((least_prime_intersection_isBigO hp hell).const_mul_left (-1)).mono hF
  have hL : (fun n : ℕ => signProbability n (HasLowDegreeCyclotomicDivisor (ell+1))-
      2*signProbability n (fun p => cyclotomic ell ℤ ∣ p))=O[leastPrimeFilter ell]
        (fun n : ℕ => ((n+1:ℕ):ℝ)^(-((ell+1:ℕ):ℝ)/2)) := by
    apply hpairs.congr' _ Filter.EventuallyEq.rfl
    filter_upwards [hstate] with n hn
    rw [low_least_prime_probability_eq hp hell hn.1 hn.2]
    ring
  have hP := (signProbability_prime_asymptotic hp).const_mul_left 2
  have he : -((ell-1:ℕ):ℝ)/2-1= -((ell+1:ℕ):ℝ)/2 := by
    rw [Nat.cast_sub hp.pos,Nat.cast_one,Nat.cast_add,Nat.cast_one]
    ring
  rw [he] at hP
  have hM : (fun n : ℕ => 2*signProbability n (fun p => cyclotomic ell ℤ ∣ p)-
      corollary12LeastPrimeTerm ell n)=O[leastPrimeFilter ell]
        (fun n : ℕ => ((n+1:ℕ):ℝ)^(-((ell+1:ℕ):ℝ)/2)) := by
    apply (hP.mono hF).congr' _ Filter.EventuallyEq.rfl
    filter_upwards [hstate] with n hn
    have hd : ell ∣ n+1 := hn.2 ▸ Nat.minFac_dvd (n+1)
    dsimp only [primeDivisorLeadingTerm,corollary12LeastPrimeTerm]
    rw [if_pos hd]
    ring
  have h := (hR.add hL).add hM
  convert! h using 1
  funext n
  ring

#print axioms least_prime_reducibility_error
end AiMath.Littlewood
