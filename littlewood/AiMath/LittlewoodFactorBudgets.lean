module

public import AiMath.LittlewoodMahlerBudget
public import AiMath.LittlewoodDivisorSplit
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

namespace AiMath.Littlewood
open Polynomial UniqueFactorizationMonoid
open scoped BigOperators Classical

/-- The logarithmic Mahler measure of an integer product, retaining repeated
factors. No irreducibility or monicity assumptions are required. -/
theorem int_log_mahler_multiset_prod (s : Multiset ℤ[X]) (hs : 0 ∉ s) :
    Real.log (s.prod.map (Int.castRingHom ℂ)).mahlerMeasure =
      (s.map (fun p => Real.log (p.map (Int.castRingHom ℂ)).mahlerMeasure)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    have hp : p ≠ 0 := by simpa using fun h => hs (by simp [h])
    have htail : 0 ∉ s := fun h => hs (Multiset.mem_cons_of_mem h)
    have hprod : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h => htail h)
    simp only [Multiset.prod_cons,Polynomial.map_mul,mahlerMeasure_mul,
      Multiset.map_cons,Multiset.sum_cons]
    rw [Real.log_mul (ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_mahlerMeasure_of_ne_zero hp)))
      (ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_mahlerMeasure_of_ne_zero hprod))), ih htail]

/-- Total logarithmic Mahler measure bounds the multiplicity-weighted
logarithmic measures of all normalized irreducible factors. -/
theorem normalized_factor_log_budget (D : ℤ[X]) (hD : D ≠ 0) :
    ∑ p ∈ (normalizedFactors D).toFinset,
      ((normalizedFactors D).count p : ℝ) * Real.log (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤
        Real.log (D.map (Int.castRingHom ℂ)).mahlerMeasure := by
  have hgroup := Finset.sum_multiset_map_count (normalizedFactors D)
    (fun p : ℤ[X] => Real.log (p.map (Int.castRingHom ℂ)).mahlerMeasure)
  simp only [nsmul_eq_mul] at hgroup
  rw [← hgroup, ← int_log_mahler_multiset_prod _ (zero_notMem_normalizedFactors D)]
  apply Real.log_le_log
  · exact lt_of_lt_of_le zero_lt_one
      (one_le_mahlerMeasure_of_ne_zero (ne_zero_of_dvd_ne_zero hD (prod_normalizedFactors hD).dvd))
  · exact OdlyzkoPoonen.int_mahlerMeasure_le_of_dvd (prod_normalizedFactors hD).dvd hD

/-- A nonzero nonunit integer polynomial of Mahler measure at most one
cannot have degree zero. This includes possible constant irreducible factors. -/
theorem natDegree_pos_of_nonunit_mahler_le_one (p : ℤ[X]) (hp : p ≠ 0)
    (hu : ¬ IsUnit p) (hM : (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ 1) :
    0 < p.natDegree := by
  by_contra hn
  have hconst := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos hn)
  have hnorm : |(p.coeff 0 : ℝ)| ≤ 1 := by
    rw [hconst,Polynomial.map_C,mahlerMeasure_const] at hM
    change ‖(p.coeff 0 : ℂ)‖ ≤ 1 at hM
    rwa [Complex.norm_intCast] at hM
  have hi : |p.coeff 0| ≤ 1 := by exact_mod_cast hnorm
  have hz : p.coeff 0 ≠ 0 := by
    intro h
    apply hp
    rw [hconst,h]
    simp
  have hunit : IsUnit (p.coeff 0) := by
    rw [Int.isUnit_iff]
    have hb := abs_le.mp hi
    omega
  exact hu (hconst ▸ hunit.map Polynomial.C)

#print axioms normalized_factor_degree_budget
#print axioms normalized_factor_log_budget
#print axioms natDegree_pos_of_nonunit_mahler_le_one
end AiMath.Littlewood
