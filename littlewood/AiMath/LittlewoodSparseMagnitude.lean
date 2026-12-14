module

public import AiMath.LittlewoodIntegerEncoding
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped BigOperators Classical

/-- The literal Cauchy--Schwarz magnitude budget used before Lemma 2.1's
support/sign/composition count. No sign-coefficient hypothesis is imposed. -/
theorem sparse_magnitude_bound (D : ℤ[X]) (N s : ℕ)
    (hnorm : (∑ i ∈ D.support, D.coeff i^2) ≤ 4*(N+1:ℤ))
    (hs : D.support.card ≤ s) :
    (∑ i ∈ D.support, |(D.coeff i : ℝ)|) ≤ 2*Real.sqrt ((N+1:ℝ)*s) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq D.support
    (fun i => |(D.coeff i:ℝ)|) (fun _ => (1:ℝ))
  simp only [mul_one, sq_abs, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hnormR : (∑ i ∈ D.support, (D.coeff i:ℝ)^2) ≤ 4*(N+1:ℝ) := by
    exact_mod_cast hnorm
  have hsR : (D.support.card:ℝ) ≤ s := by exact_mod_cast hs
  have hsq : (∑ i ∈ D.support, |(D.coeff i:ℝ)|)^2 ≤ 4*((N+1:ℝ)*s) := by
    calc
      _ ≤ (∑ i ∈ D.support, (D.coeff i:ℝ)^2)*(D.support.card:ℝ) := hcs
      _ ≤ (4*(N+1:ℝ))*(s:ℝ) := mul_le_mul hnormR hsR (by positivity) (by positivity)
      _ = _ := by ring
  have hsqrt := Real.sq_sqrt (show 0≤(N+1:ℝ)*s by positivity)
  have hroot := Real.sqrt_nonneg ((N+1:ℝ)*s)
  nlinarith

#print axioms sparse_magnitude_bound

theorem sparse_natAbs_magnitude_floor (D : ℤ[X]) (N s : ℕ)
    (hnorm : (∑ i ∈ D.support, D.coeff i^2) ≤ 4*(N+1:ℤ))
    (hs : D.support.card ≤ s) :
    (∑ i ∈ D.support, (D.coeff i).natAbs) ≤
      Nat.floor (2*Real.sqrt ((N+1:ℝ)*s)) := by
  apply Nat.le_floor
  have he (z : ℤ) : (z.natAbs:ℝ)=|(z:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  simpa only [Nat.cast_sum,he] using sparse_magnitude_bound D N s hnorm hs

#print axioms sparse_natAbs_magnitude_floor
end AiMath.Littlewood
