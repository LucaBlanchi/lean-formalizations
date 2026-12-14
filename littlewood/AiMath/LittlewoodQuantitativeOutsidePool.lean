module

public import AiMath.LittlewoodNormalizedMahlerGap

@[expose] public section

namespace AiMath.Littlewood
open Polynomial UniqueFactorizationMonoid
open scoped Classical BigOperators

/-- The factor budget needs a gap only for actual normalized irreducible
factors, not a stronger gap for every polynomial of bounded degree. -/
theorem outside_small_pool_multiplicity_bound_normalized_gap (D : ℤ[X]) (hD : D ≠ 0)
    (L : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ p : ℤ[X], p ∈ normalizedFactors D →
      1 < (p.map (Int.castRingHom ℂ)).mahlerMeasure →
      δ ≤ Real.log (p.map (Int.castRingHom ℂ)).mahlerMeasure) :
    ((∑ p ∈ (normalizedFactors D).toFinset.filter (fun p => p ∉ smallMahlerPool L),
      (normalizedFactors D).count p : ℕ) : ℝ) ≤
      (D.natDegree : ℝ)/(L+1:ℝ) + Real.log (D.map (Int.castRingHom ℂ)).mahlerMeasure/δ := by
  let s := (normalizedFactors D).toFinset
  let t := s.filter (fun p => p ∉ smallMahlerPool L)
  have hL : 0 < (L+1:ℝ) := by positivity
  have hlog : ∀ p ∈ s, 0 ≤ Real.log (p.map (Int.castRingHom ℂ)).mahlerMeasure := by
    intro p hp
    exact Real.log_nonneg (one_le_mahlerMeasure_of_ne_zero
      (ne_zero_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hp)))
  have heach : ∀ p ∈ t, ((normalizedFactors D).count p : ℝ) ≤
      ((normalizedFactors D).count p : ℝ)*(p.natDegree : ℝ)/(L+1:ℝ) +
      ((normalizedFactors D).count p : ℝ)*Real.log (p.map (Int.castRingHom ℂ)).mahlerMeasure/δ := by
    intro p hp
    obtain ⟨hps,hnot⟩ := Finset.mem_filter.mp hp
    have hm : 0 ≤ ((normalizedFactors D).count p : ℝ) := by positivity
    by_cases hlarge : L < p.natDegree
    · have hdeg : (L+1:ℝ) ≤ p.natDegree := by exact_mod_cast hlarge
      have hx : ((normalizedFactors D).count p : ℝ) ≤
          ((normalizedFactors D).count p : ℝ)*p.natDegree/(L+1:ℝ) := by
        apply (le_div_iff₀ hL).mpr
        exact mul_le_mul_of_nonneg_left hdeg hm
      have hy : 0 ≤ ((normalizedFactors D).count p : ℝ)*
          Real.log (p.map (Int.castRingHom ℂ)).mahlerMeasure/δ :=
        div_nonneg (mul_nonneg hm (hlog p hps)) hδ.le
      linarith
    · have hdeg : p.natDegree ≤ L := Nat.le_of_not_gt hlarge
      have hM : 1 < (p.map (Int.castRingHom ℂ)).mahlerMeasure := by
        by_contra hn
        exact hnot ((mem_smallMahlerPool p L).mpr ⟨hdeg,le_of_not_gt hn⟩)
      have hx : ((normalizedFactors D).count p : ℝ) ≤
          ((normalizedFactors D).count p : ℝ)*Real.log (p.map (Int.castRingHom ℂ)).mahlerMeasure/δ := by
        apply (le_div_iff₀ hδ).mpr
        exact mul_le_mul_of_nonneg_left (hgap p (Multiset.mem_toFinset.mp hps) hM) hm
      have hy : 0 ≤ ((normalizedFactors D).count p : ℝ)*p.natDegree/(L+1:ℝ) := by positivity
      linarith
  have hdegSum : (∑ p ∈ t, ((normalizedFactors D).count p : ℝ)*(p.natDegree:ℝ)) ≤ D.natDegree := by
    calc
      _ ≤ ∑ p ∈ s, ((normalizedFactors D).count p : ℝ)*(p.natDegree:ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (by intro p _ _; positivity)
      _ ≤ D.natDegree := by exact_mod_cast normalized_factor_degree_budget D hD
  have hlogSum : (∑ p ∈ t, ((normalizedFactors D).count p : ℝ)*
      Real.log (p.map (Int.castRingHom ℂ)).mahlerMeasure) ≤
      Real.log (D.map (Int.castRingHom ℂ)).mahlerMeasure := by
    calc
      _ ≤ ∑ p ∈ s, ((normalizedFactors D).count p : ℝ)*
          Real.log (p.map (Int.castRingHom ℂ)).mahlerMeasure :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (by intro p hp _; exact mul_nonneg (by positivity) (hlog p hp))
      _ ≤ _ := normalized_factor_log_budget D hD
  calc
    _ = ∑ p ∈ t, ((normalizedFactors D).count p : ℝ) := by push_cast; rfl
    _ ≤ ∑ p ∈ t, (((normalizedFactors D).count p : ℝ)*p.natDegree/(L+1:ℝ) +
        ((normalizedFactors D).count p : ℝ)*Real.log (p.map (Int.castRingHom ℂ)).mahlerMeasure/δ) :=
      Finset.sum_le_sum heach
    _ = (∑ p ∈ t, ((normalizedFactors D).count p : ℝ)*p.natDegree)/(L+1:ℝ) +
        (∑ p ∈ t, ((normalizedFactors D).count p : ℝ)*
          Real.log (p.map (Int.castRingHom ℂ)).mahlerMeasure)/δ := by
      rw [Finset.sum_add_distrib,Finset.sum_div,Finset.sum_div]
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_right hdegSum hL.le)
      (div_le_div_of_nonneg_right hlogSum hδ.le)


#print axioms outside_small_pool_multiplicity_bound_normalized_gap
end AiMath.Littlewood
