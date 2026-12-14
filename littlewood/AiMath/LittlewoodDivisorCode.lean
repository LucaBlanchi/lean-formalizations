module

public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.RingTheory.EuclideanDomain
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.Finite
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

namespace AiMath.Littlewood
open Polynomial UniqueFactorizationMonoid
open scoped BigOperators Classical

variable {R : Type*} [CommRing R] [DecidableEq R] [IsDomain R]
  [NormalizationMonoid R] [UniqueFactorizationMonoid R]

abbrev MonicDivisor (D : R[X]) := { H : R[X] // H.Monic ∧ H ∣ D }

abbrev DivisorExponentChoice (D : R[X]) :=
  (p : (normalizedFactors D).toFinset) → Fin ((normalizedFactors D).count p.val+1)

/-- A monic divisor is encoded by its irreducible-factor multiplicities.
The code retains multiplicities rather than replacing them by a set. -/
noncomputable def monicDivisorCode (D : R[X]) (hD : D≠0)
    (H : MonicDivisor D) : DivisorExponentChoice D := fun p =>
  ⟨(normalizedFactors H.val).count p.val, Nat.lt_succ_iff.mpr
    (Multiset.le_iff_count.mp
      ((dvd_iff_normalizedFactors_le_normalizedFactors H.property.1.ne_zero hD).mp H.property.2) p.val)⟩

theorem monicDivisorCode_injective (D : R[X]) (hD : D≠0) :
    Function.Injective (monicDivisorCode D hD) := by
  intro H K heq
  apply Subtype.ext
  apply eq_of_monic_of_associated H.property.1 K.property.1
  apply (associated_iff_normalizedFactors_eq_normalizedFactors H.property.1.ne_zero K.property.1.ne_zero).mpr
  apply Multiset.ext.mpr
  intro p
  by_cases hp : p ∈ (normalizedFactors D).toFinset
  · exact congrArg (fun f : DivisorExponentChoice D => (f ⟨p,hp⟩).val) heq
  · have hz : (normalizedFactors D).count p=0 :=
      Multiset.count_eq_zero.mpr (by simpa only [Multiset.mem_toFinset] using hp)
    have hH := Multiset.le_iff_count.mp
      ((dvd_iff_normalizedFactors_le_normalizedFactors H.property.1.ne_zero hD).mp H.property.2) p
    have hK := Multiset.le_iff_count.mp
      ((dvd_iff_normalizedFactors_le_normalizedFactors K.property.1.ne_zero hD).mp K.property.2) p
    omega

/-- Uniform finite bound for the full family of monic divisors over a unique factorization domain. -/
theorem monic_divisor_card_le_factor_choices (D : R[X]) (hD : D≠0) :
    Nat.card (MonicDivisor D) ≤
      ∏ p ∈ (normalizedFactors D).toFinset, ((normalizedFactors D).count p+1) := by
  let := Polynomial.fintypeSubtypeMonicDvd D hD
  rw [Nat.card_eq_fintype_card]
  calc
    _ ≤ Fintype.card (DivisorExponentChoice D) :=
      Fintype.card_le_of_injective _ (monicDivisorCode_injective D hD)
    _ = _ := by
      simp only [DivisorExponentChoice,Fintype.card_pi,Fintype.card_fin]
      exact (normalizedFactors D).toFinset.prod_coe_sort (fun p => (normalizedFactors D).count p+1)

/-- Total degree bounds the multiplicity-weighted degrees of all normalized
irreducible factors over a unique factorization domain. Nonunit integer
content is permitted in the integer specialization. -/
theorem normalized_factor_degree_budget (D : R[X]) (hD : D ≠ 0) :
    ∑ p ∈ (normalizedFactors D).toFinset,
      (normalizedFactors D).count p * p.natDegree ≤ D.natDegree := by
  have hgroup := Finset.sum_multiset_map_count (normalizedFactors D) Polynomial.natDegree
  simp only [nsmul_eq_mul,Nat.cast_id] at hgroup
  rw [← hgroup, ← natDegree_multiset_prod _ (zero_notMem_normalizedFactors D)]
  exact natDegree_le_of_dvd (prod_normalizedFactors hD).dvd hD

#print axioms monicDivisorCode_injective
#print axioms monic_divisor_card_le_factor_choices
end AiMath.Littlewood
