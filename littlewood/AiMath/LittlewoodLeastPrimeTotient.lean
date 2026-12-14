module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Tactic

@[expose] public section

namespace AiMath.Littlewood

/-- The arithmetic gap used after classifying the admissible odd part of a
cyclotomic order. Equality at the lowest degree forces that odd part to be
the fixed least prime itself. -/
theorem least_prime_totient_gap {M ell u : ℕ} (hp : ell.Prime) (hell : Odd ell)
    (hmin : M.minFac=ell) (hu : Odd u) (hu1 : 1<u) (hudvd : u ∣ M) :
    u=ell ∨ ell+1≤u.totient := by
  by_cases hlarge : ell+1≤u.totient
  · exact Or.inr hlarge
  left
  have hu2 : 2<u := by obtain ⟨a,ha⟩ := hu; omega
  have hφeven := Nat.totient_even hu2
  have hφsmall : u.totient≤ell-1 := by
    obtain ⟨a,ha⟩ := hell
    obtain ⟨b,hb⟩ := hφeven
    omega
  have hprime : u.minFac.Prime := Nat.minFac_prime (by omega)
  have hminle : ell≤u.minFac := by
    rw [← hmin]
    exact Nat.minFac_le_of_dvd hprime.two_le ((Nat.minFac_dvd u).trans hudvd)
  have hφle : u.minFac-1≤u.totient := by
    have h := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega : 0<u))
      (Nat.totient_dvd_of_dvd (Nat.minFac_dvd u))
    rwa [Nat.totient_prime hprime] at h
  have hell2 := hp.two_le
  have hp2 := hprime.two_le
  have heq : u.minFac=ell := by omega
  have hd : ell ∣ u := heq ▸ Nat.minFac_dvd u
  have hφeq : ell.totient=u.totient := by rw [Nat.totient_prime hp]; omega
  rcases Nat.eq_or_eq_of_totient_eq_totient hd hφeq with he | he
  · exact he.symm
  · obtain ⟨a,ha⟩ := hu
    omega

#print axioms least_prime_totient_gap
end AiMath.Littlewood
