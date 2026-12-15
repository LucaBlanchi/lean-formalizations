module

public import Matrices.LocalOrderGrid
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace Matrices.LocalOrder

open MvPolynomial

/-- Bounded valuation for at least one evaluation of any primitive polynomial,
uniform in both the coefficients and the prime. -/
theorem exists_good_power (ι : Type) [Finite ι] (d : ℕ) :
    ∃ N : ℕ,0 < N ∧ ∀ (P : MvPolynomial ι ℤ),P.totalDegree ≤ d →
      ∀ p : ℕ,p.Prime → MvPolynomial.map (Int.castRingHom (ZMod p)) P ≠ 0 →
      ∃ x : ι → ZMod (p^N),eval₂Hom (Int.castRingHom (ZMod (p^N))) x P ≠ 0 := by
  obtain ⟨N,hN,h⟩ := evaluation_multiple ι d
  refine ⟨N,hN,?_⟩
  intro P hd p hp hP
  by_contra! hz
  have he (x : ι → ℤ) : ((p^N : ℕ) : ℤ) ∣ eval x P := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    let f := Int.castRingHom (ZMod (p^N))
    have hg : f.comp (eval x) = eval₂Hom f (fun i => f (x i)) := by ext i <;> simp
    exact (DFunLike.congr_fun hg P).trans (hz _)
  apply hP
  ext α
  rw [coeff_map]
  change (P.coeff α : ZMod p) = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  by_contra hc
  have hq : (p:ℤ)^N ∣ (N:ℤ) * P.coeff α := by
    simpa only [Nat.cast_pow] using h P hd _ he α
  have hh : (p:ℤ)^N ∣ (N:ℤ) :=
    (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_right N hc hq
  have ht : p^N ∣ N := by exact_mod_cast hh
  exact (Nat.not_lt_of_ge (Nat.le_of_dvd hN ht)) (N.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_left hp.two_le N))

end Matrices.LocalOrder
