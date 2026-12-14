module

public import AiMath.LittlewoodMahlerNorm
public import OdlyzkoPoonen.Analysis.UniformQuantitativeMahler
public import OdlyzkoPoonen.Analysis.IntegerMahlerMeasure

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped BigOperators Classical

/-- Multiplicativity retains repeated factors, indexed independently. -/
theorem int_mahler_finset_prod {ι : Type*} (s : Finset ι) (J : ι → ℤ[X]) :
    ((∏ i ∈ s, J i).map (Int.castRingHom ℂ)).mahlerMeasure =
      ∏ i ∈ s, ((J i).map (Int.castRingHom ℂ)).mahlerMeasure := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.prod_insert,ha,Polynomial.map_mul,mahlerMeasure_mul,ih]

/-- Any indexed collection of factors whose product divides D spends at most
log M(D) in total. Indices allow the same irreducible factor to occur repeatedly. -/
theorem factor_log_mahler_budget {ι : Type*} (s : Finset ι) (J : ι → ℤ[X])
    (D : ℤ[X]) (hD : D ≠ 0) (hJ : ∀ i ∈ s, J i ≠ 0)
    (hdiv : (∏ i ∈ s, J i) ∣ D) :
    ∑ i ∈ s, Real.log ((J i).map (Int.castRingHom ℂ)).mahlerMeasure ≤
      Real.log (D.map (Int.castRingHom ℂ)).mahlerMeasure := by
  have hpos : ∀ i ∈ s, 0 < ((J i).map (Int.castRingHom ℂ)).mahlerMeasure := by
    intro i hi
    exact lt_of_lt_of_le zero_lt_one (one_le_mahlerMeasure_of_ne_zero (hJ i hi))
  rw [← Real.log_prod (fun i hi => (hpos i hi).ne'), ← int_mahler_finset_prod]
  apply Real.log_le_log
  · exact lt_of_lt_of_le zero_lt_one
      (one_le_mahlerMeasure_of_ne_zero (Finset.prod_ne_zero_iff.mpr hJ))
  · exact OdlyzkoPoonen.int_mahlerMeasure_le_of_dvd hdiv hD

/-- Quantitative count of noncyclotomic irreducible monic factors, with
multiplicity, in every nonzero integer polynomial under the paper's norm cap.
The product-divisibility hypothesis is essential: individual divisibility alone
would incorrectly permit arbitrarily many repetitions of a single factor. -/
theorem exists_noncyclotomic_factor_count_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (N t : ℕ) (D : ℤ[X])
      (J : Fin t → ℤ[X]), N₀ ≤ N → D ≠ 0 → D.natDegree ≤ N →
      (∑ i ∈ D.support, D.coeff i^2) ≤ 4*(N+1:ℤ) →
      (∀ i, (J i).Monic ∧ Irreducible ((J i).map (Int.castRingHom ℚ)) ∧
        (J i).coeff 0 ≠ 0 ∧ ¬ OdlyzkoPoonen.HasCyclotomicDivisor (J i)) →
      (∏ i, J i) ∣ D →
      (t:ℝ) * (c / Real.log (N:ℝ)^3) ≤ Real.log (2*Real.sqrt (N+1:ℝ)) := by
  obtain ⟨c,hc,N₀,hN₀,hgap⟩ := OdlyzkoPoonen.exists_uniform_quantitative_log_mahler_bound
  refine ⟨c,hc,N₀,hN₀,?_⟩
  intro N t D J hN hD hdeg hnorm hJ hprod
  have hdvd : ∀ i, J i ∣ D := fun i =>
    (Finset.dvd_prod_of_mem J (Finset.mem_univ i)).trans hprod
  calc
    (t:ℝ) * (c / Real.log (N:ℝ)^3) =
        ∑ _i : Fin t, c / Real.log (N:ℝ)^3 := by simp
    _ ≤ ∑ i, Real.log ((J i).map (Int.castRingHom ℂ)).mahlerMeasure := by
      apply Finset.sum_le_sum
      intro i _
      exact hgap (hJ i).1 (hJ i).2.1 (hJ i).2.2.1 (hJ i).2.2.2 N hN
        ((natDegree_le_of_dvd (hdvd i) hD).trans hdeg)
    _ ≤ Real.log (D.map (Int.castRingHom ℂ)).mahlerMeasure :=
      factor_log_mahler_budget Finset.univ J D hD (fun i _ => (hJ i).1.ne_zero) hprod
    _ ≤ Real.log (2*Real.sqrt (N+1:ℝ)) := by
      apply Real.log_le_log
      · exact lt_of_lt_of_le zero_lt_one (one_le_mahlerMeasure_of_ne_zero hD)
      · exact int_mahler_le_two_sqrt D N hnorm

#print axioms exists_noncyclotomic_factor_count_bound
end AiMath.Littlewood
