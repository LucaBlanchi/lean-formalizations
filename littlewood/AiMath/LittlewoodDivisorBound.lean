module

public import AiMath.LittlewoodSmallMahlerPool

@[expose] public section

namespace AiMath.Littlewood
open Polynomial UniqueFactorizationMonoid
open scoped BigOperators Classical

/-- A coarse logarithmic bound convenient for the qualitative subexponential
estimate; the sharper square-root Mahler bound is proved separately. -/
theorem log_mahler_le_log_two_add_log_succ (D : ℤ[X]) (hD : D ≠ 0) (N : ℕ)
    (hnorm : (∑ i ∈ D.support, D.coeff i^2) ≤ 4*(N+1:ℤ)) :
    Real.log (D.map (Int.castRingHom ℂ)).mahlerMeasure ≤ Real.log 2 + Real.log (N+1:ℝ) := by
  rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : (N+1:ℝ) ≠ 0)]
  apply Real.log_le_log
  · exact lt_of_lt_of_le zero_lt_one (one_le_mahlerMeasure_of_ne_zero hD)
  · exact (int_mahler_le_two_sqrt D N hnorm).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast (Nat.le_add_left 1 N)))) (by norm_num))

/-- A bound for the complete divisor family, uniform over the allowed integer
polynomials. L is fixed first. The finite-pool size and its Mahler gap may
depend on L; no quantitative control of them is needed to deduce exp(o(N)). -/
theorem exists_uniform_divisor_exponent_bound (L : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ) (D : ℤ[X]), D ≠ 0 → D.natDegree ≤ N →
      (∑ i ∈ D.support, D.coeff i^2) ≤ 4*(N+1:ℤ) →
      (Nat.card (MonicDivisor D) : ℝ) ≤
        Real.exp ((smallMahlerPool L).card * Real.log (N+1:ℝ) + Real.log 2 *
          ((N:ℝ)/(L+1:ℝ) + (Real.log 2 + Real.log (N+1:ℝ))/δ)) := by
  obtain ⟨δ,hδ,hgap⟩ := OdlyzkoPoonen.exists_pos_log_mahler_gap_bounded_degree L
  refine ⟨δ,hδ,?_⟩
  intro N D hD hdeg hnorm
  let r := ∑ p ∈ (normalizedFactors D).toFinset.filter (fun p => p ∉ smallMahlerPool L),
    (normalizedFactors D).count p
  have hcard := monic_divisor_card_le_split D hD (smallMahlerPool L) N r
    (fun p hp hpool => (small_pool_multiplicity_le D hD L p hp hpool).trans hdeg) (le_refl _)
  have hout : (r:ℝ) ≤ (N:ℝ)/(L+1:ℝ) + (Real.log 2 + Real.log (N+1:ℝ))/δ := by
    calc
      _ ≤ (D.natDegree:ℝ)/(L+1:ℝ) + Real.log (D.map (Int.castRingHom ℂ)).mahlerMeasure/δ :=
        outside_small_pool_multiplicity_bound D hD L δ hδ hgap
      _ ≤ _ := add_le_add
        (div_le_div_of_nonneg_right (by exact_mod_cast hdeg) (by positivity))
        (div_le_div_of_nonneg_right (log_mahler_le_log_two_add_log_succ D hD N hnorm) hδ.le)
  calc
    (Nat.card (MonicDivisor D):ℝ) ≤ (N+1:ℝ)^(smallMahlerPool L).card * (2:ℝ)^r := by
      exact_mod_cast hcard
    _ = Real.exp ((smallMahlerPool L).card * Real.log (N+1:ℝ) + (r:ℝ)*Real.log 2) := by
      rw [Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,
        Real.exp_log (by positivity),Real.exp_log (by norm_num)]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      apply add_le_add (le_refl _)
      calc
        (r:ℝ)*Real.log 2 = Real.log 2*(r:ℝ) := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hout (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))

#print axioms exists_uniform_divisor_exponent_bound
end AiMath.Littlewood
