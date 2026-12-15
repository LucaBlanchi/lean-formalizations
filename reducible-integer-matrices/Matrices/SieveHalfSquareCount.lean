module

public import Matrices.SieveHalfProgression
public import Matrices.SieveHalfChebyshev
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

namespace Matrices

open Polynomial Finset Real

lemma sieve_prime_factor_bound {n : ℕ} (hn : n ≠ 0) :
    (n.primeFactors.card:ℝ) ≤ log n / log 2 := by
  have hh : 2^n.primeFactors.card ≤ n := by
    refine le_trans ?_ (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n))
    rw [← prod_const]
    exact prod_le_prod₀ (by intros; omega) fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le
  rw [le_div_iff₀ (log_pos (by norm_num)), ← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast hh)

/-- Fully explicit square-value sieve. The loss is logarithmic in the length and
in the integer d c lc(P) Res(P,P'), independent of the starting point a. -/
theorem sieve_square_count_explicit {P : ℤ[X]} (h : 0 < P.natDegree) {d a c : ℤ}
    (hn : sieveBadFactor P d c ≠ 0) {H : ℕ} (hH : 1 < H)
    (S : Finset ℕ) (hS : S ⊆ range H) (hs : ∀ k ∈ S, ∃ z : ℤ, d * P.eval (a+c*k) = z^2) :
    (S.card:ℝ) * log 2 ≤ √H *
      ((9 * (3 + 2 * log H) + (1000*(P.natDegree:ℝ)^2 + 1 +
        log (sieveBadFactor P d c).natAbs / log 2)) * log (√H) + log 2 + log (√H + 2)) := by
  let R := (sieveBadFactor P d c).natAbs
  let D := range (1000*P.natDegree^2 + 1) ∪ R.primeFactors
  have hR : R ≠ 0 := Int.natAbs_ne_zero.mpr hn
  have hc : (D.card:ℝ) ≤ 1000*(P.natDegree:ℝ)^2 + 1 + log R / log 2 := by
    have hh : D.card ≤ 1000*P.natDegree^2 + 1 + R.primeFactors.card :=
      (card_union_le _ _).trans_eq (by rw [card_range])
    exact le_trans (by exact_mod_cast hh)
      (add_le_add le_rfl (sieve_prime_factor_bound hR))
  have he (p : ℕ) (hp : Nat.Prime p) (_ : p^2 ≤ H) (hd : p ∉ D) :
      10 * (S.image (fun a => a%p)).card ≤ 9*p := by
    have hlarge : 1000*P.natDegree^2 < p := by
      by_contra! hh
      exact hd (mem_union_left _ (mem_range.mpr (Nat.lt_succ_of_le hh)))
    apply sieve_progression_mod h S hs hp hlarge
    intro hdiv
    apply hd
    exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdiv, hR⟩)
  have hsqrt : (1:ℝ) ≤ √H := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ H by positivity), Real.sqrt_nonneg (H:ℝ),
      show (1:ℝ) < H by exact_mod_cast hH]
  have hl := log_nonneg hsqrt
  refine (sieve_half hH hS he).trans ?_
  gcongr

end Matrices
