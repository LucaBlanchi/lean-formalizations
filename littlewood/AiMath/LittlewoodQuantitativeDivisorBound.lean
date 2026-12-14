module

public import AiMath.LittlewoodQuantitativeOutsidePool
public import AiMath.LittlewoodDivisorBound

@[expose] public section

namespace AiMath.Littlewood
open Polynomial UniqueFactorizationMonoid Filter
open scoped Classical BigOperators

/-- The uniform explicit exponent before optimizing the cutoff L. The
constant and degree threshold are chosen before L and before D. -/
theorem exists_quantitative_divisor_exponent_bound :
    ∃ c : ℝ, 0<c ∧ ∃ N₀ : ℕ, 2≤N₀ ∧ ∀ N : ℕ, N₀≤N → ∀ (L : ℕ) (D : ℤ[X]),
      D≠0 → D.natDegree≤N → (∑ i∈D.support,D.coeff i^2)≤4*(N+1:ℤ) →
      (Nat.card (MonicDivisor D):ℝ)≤Real.exp
        (((2*L^2+2:ℕ):ℝ)*Real.log (N+1:ℝ)+Real.log 2*
          ((N:ℝ)/(L+1:ℝ)+(Real.log 2+Real.log (N+1:ℝ))/(c/Real.log (N:ℝ)^3))) := by
  obtain ⟨c,hc,N₀,hN₀,hgap⟩ := exists_normalized_irreducible_log_mahler_gap
  refine ⟨c,hc,N₀,hN₀,?_⟩
  intro N hN L D hD hdeg hnorm
  obtain ⟨hl,hg⟩ := hgap N hN
  have hl0 : 0<Real.log (N:ℝ) := by linarith
  let δ := c/Real.log (N:ℝ)^3
  have hδ : 0<δ := by dsimp [δ]; positivity
  let s := (normalizedFactors D).toFinset
  let pool := s.filter (fun p => p∈smallMahlerPool L)
  let r := ∑ p∈s.filter (fun p => p∉smallMahlerPool L),(normalizedFactors D).count p
  have hcardPool : pool.card≤2*L^2+2 := by
    apply le_trans (Finset.card_le_card (show pool⊆cyclotomicCutoffPool L from ?_))
      (cyclotomicCutoffPool_card L)
    intro p hp
    obtain ⟨hps,hpool⟩ := Finset.mem_filter.mp hp
    have hmem : p∈normalizedFactors D := Multiset.mem_toFinset.mp hps
    exact measure_one_irreducible_mem_cutoffPool (irreducible_of_normalized_factor p hmem)
      (normalize_normalized_factor p hmem) L ((mem_smallMahlerPool p L).mp hpool).1
      ((mem_smallMahlerPool p L).mp hpool).2
  have hfilter : s.filter (fun p => p∉pool)=s.filter (fun p => p∉smallMahlerPool L) := by
    ext p
    simp only [pool,Finset.mem_filter]
    tauto
  have hcard := monic_divisor_card_le_split D hD pool N r
    (fun p hp hpool => (small_pool_multiplicity_le D hD L p hp
      (Finset.mem_filter.mp hpool).2).trans hdeg)
    (by rw [hfilter])
  have hout : (r:ℝ)≤(N:ℝ)/(L+1:ℝ)+(Real.log 2+Real.log (N+1:ℝ))/δ := by
    calc
      _≤(D.natDegree:ℝ)/(L+1:ℝ)+Real.log (D.map (Int.castRingHom ℂ)).mahlerMeasure/δ := by
        apply outside_small_pool_multiplicity_bound_normalized_gap D hD L δ hδ
        intro p hp hM
        exact hg p (irreducible_of_normalized_factor p hp) (normalize_normalized_factor p hp)
          ((Polynomial.natDegree_le_of_dvd (dvd_of_mem_normalizedFactors hp) hD).trans hdeg) hM
      _≤_ := add_le_add
        (div_le_div_of_nonneg_right (by exact_mod_cast hdeg) (by positivity))
        (div_le_div_of_nonneg_right (log_mahler_le_log_two_add_log_succ D hD N hnorm) hδ.le)
  have hlog : 0≤Real.log (N+1:ℝ) := Real.log_nonneg (by have := Nat.cast_nonneg (α:=ℝ) N; linarith)
  have hlog2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  calc
    (Nat.card (MonicDivisor D):ℝ)≤(N+1:ℝ)^pool.card*(2:ℝ)^r := by exact_mod_cast hcard
    _=Real.exp ((pool.card:ℝ)*Real.log (N+1:ℝ)+(r:ℝ)*Real.log 2) := by
      rw [Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,
        Real.exp_log (by positivity),Real.exp_log (by norm_num)]
    _≤_ := by
      apply Real.exp_le_exp.mpr
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcardPool) hlog
      · simpa only [mul_comm] using mul_le_mul_of_nonneg_left hout hlog2

#print axioms exists_quantitative_divisor_exponent_bound
end AiMath.Littlewood
