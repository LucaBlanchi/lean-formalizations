module

public import AiMath.LittlewoodFactorBudgets

@[expose] public section

namespace AiMath.Littlewood
open Polynomial UniqueFactorizationMonoid
open scoped BigOperators Classical NNReal

/-- Integer polynomials of bounded degree and measure at most one form a
fixed finite pool. Including zero and units only enlarges the pool. -/
noncomputable def smallMahlerPool (L : ℕ) : Finset ℤ[X] :=
  (finite_mahlerMeasure_le L (1 : ℝ≥0)).toFinset

theorem mem_smallMahlerPool (p : ℤ[X]) (L : ℕ) :
    p ∈ smallMahlerPool L ↔ p.natDegree ≤ L ∧
      (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ 1 := by
  simp [smallMahlerPool]

/-- Multiplicity in the small pool is bounded by the degree of D. The
irreducible nonunit condition excludes constant measure-one factors. -/
theorem small_pool_multiplicity_le (D : ℤ[X]) (hD : D ≠ 0) (L : ℕ)
    (p : ℤ[X]) (hp : p ∈ (normalizedFactors D).toFinset) (hpool : p ∈ smallMahlerPool L) :
    (normalizedFactors D).count p ≤ D.natDegree := by
  have hmem := Multiset.mem_toFinset.mp hp
  have hpos := natDegree_pos_of_nonunit_mahler_le_one p
    (ne_zero_of_mem_normalizedFactors hmem)
    (irreducible_of_normalized_factor p hmem).not_isUnit
    ((mem_smallMahlerPool p L).mp hpool).2
  calc
    (normalizedFactors D).count p ≤ (normalizedFactors D).count p * p.natDegree :=
      Nat.le_mul_of_pos_right _ hpos
    _ ≤ ∑ q ∈ (normalizedFactors D).toFinset, (normalizedFactors D).count q * q.natDegree :=
      Finset.single_le_sum (f := fun q : ℤ[X] => (normalizedFactors D).count q * q.natDegree)
        (fun _ _ => Nat.zero_le _) hp
    _ ≤ D.natDegree := normalized_factor_degree_budget D hD

/-- Every factor outside the fixed pool consumes either degree or a positive
amount of logarithmic Mahler measure. The gap depends on L, not on D. -/
theorem outside_small_pool_multiplicity_bound (D : ℤ[X]) (hD : D ≠ 0)
    (L : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ p : ℤ[X], p.natDegree ≤ L →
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
        exact mul_le_mul_of_nonneg_left (hgap p hdeg hM) hm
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

#print axioms outside_small_pool_multiplicity_bound
end AiMath.Littlewood
