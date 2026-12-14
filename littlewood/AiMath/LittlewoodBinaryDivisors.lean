module

public import AiMath.LittlewoodDivisorSplit
public import AiMath.LittlewoodReduction

@[expose] public section

set_option maxHeartbeats 1000000

namespace AiMath.Littlewood
open Polynomial UniqueFactorizationMonoid
open scoped BigOperators Classical

/-- All binary polynomials of degree at most L, including zero and units.
These extra elements only enlarge the pool used to count small irreducibles. -/
noncomputable def binaryDegreePool (L : ℕ) : Finset (ZMod 2)[X] :=
  Finset.univ.image (fun v : Fin (L+1) → ZMod 2 => ofFn (L+1) v)

theorem mem_binaryDegreePool (p : (ZMod 2)[X]) (L : ℕ) :
    p ∈ binaryDegreePool L ↔ p.natDegree ≤ L := by
  constructor
  · intro hp
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hp
    have h := ofFn_natDegree_lt (by omega : 1≤L+1) v
    omega
  · intro hp
    apply Finset.mem_image.mpr
    exact ⟨toFn (L+1) p,Finset.mem_univ _,
      ofFn_comp_toFn_eq_id_of_natDegree_lt (by omega)⟩

theorem card_binaryDegreePool (L : ℕ) : (binaryDegreePool L).card = 2^(L+1) := by
  rw [binaryDegreePool,Finset.card_image_of_injective _ (injective_ofFn (R:=ZMod 2) (L+1))]
  simp

/-- Every irreducible factor over F₂ has positive degree, so its multiplicity
is bounded by the degree of the product. Repeated factors are retained. -/
theorem binary_factor_multiplicity_le (D : (ZMod 2)[X]) (hD : D ≠ 0)
    (p : (ZMod 2)[X]) (hp : p ∈ (normalizedFactors D).toFinset) :
    (normalizedFactors D).count p ≤ D.natDegree := by
  have hpos := (irreducible_of_normalized_factor p (Multiset.mem_toFinset.mp hp)).natDegree_pos
  calc
    (normalizedFactors D).count p ≤ (normalizedFactors D).count p * p.natDegree :=
      Nat.le_mul_of_pos_right _ hpos
    _ ≤ ∑ q ∈ (normalizedFactors D).toFinset, (normalizedFactors D).count q * q.natDegree :=
      Finset.single_le_sum (f:=fun q : (ZMod 2)[X] => (normalizedFactors D).count q*q.natDegree)
        (fun _ _ => Nat.zero_le _) hp
    _ ≤ D.natDegree := normalized_factor_degree_budget D hD

/-- The total multiplicity of factors outside the low-degree pool is at
most deg D/(L+1), with the cutoff kept integral. -/
theorem binary_large_factor_multiplicity_le (D : (ZMod 2)[X]) (hD : D ≠ 0) (L : ℕ) :
    (∑ p ∈ (normalizedFactors D).toFinset.filter (fun p => p ∉ binaryDegreePool L),
      (normalizedFactors D).count p) ≤ D.natDegree/(L+1) := by
  apply (Nat.le_div_iff_mul_le (by omega : 0<L+1)).mpr
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ p ∈ (normalizedFactors D).toFinset.filter (fun p => p ∉ binaryDegreePool L),
        (normalizedFactors D).count p*p.natDegree := by
      apply Finset.sum_le_sum
      intro p hp
      have hn := (Finset.mem_filter.mp hp).2
      have hdeg : L+1 ≤ p.natDegree := by
        by_contra h
        exact hn ((mem_binaryDegreePool p L).mpr (by omega))
      exact Nat.mul_le_mul_left _ hdeg
    _ ≤ ∑ p ∈ (normalizedFactors D).toFinset, (normalizedFactors D).count p*p.natDegree :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Nat.zero_le _)
    _ ≤ D.natDegree := normalized_factor_degree_budget D hD

/-- Explicit divisor-count bound at any cutoff L. This is uniform in D and
does not assume D is squarefree; all irreducible multiplicities are counted. -/
theorem binary_divisor_cutoff_bound (D : (ZMod 2)[X]) (hD : D ≠ 0)
    (N : ℕ) (hdeg : D.natDegree ≤ N) (L : ℕ) :
    Nat.card (MonicDivisor D) ≤ (N+1)^(2^(L+1))*2^(N/(L+1)) := by
  have h := monic_divisor_card_le_split D hD (binaryDegreePool L) N (N/(L+1))
    (fun p hp _ => (binary_factor_multiplicity_le D hD p hp).trans hdeg)
    ((binary_large_factor_multiplicity_le D hD L).trans (Nat.div_le_div_right hdeg))
  rwa [card_binaryDegreePool] at h

#print axioms binary_divisor_cutoff_bound
end AiMath.Littlewood
