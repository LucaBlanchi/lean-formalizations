module

public import AiMath.LittlewoodCyclotomicEncoding
public import AiMath.LittlewoodCoordinateWeights
public import AiMath.LittlewoodCyclotomicEulerBound

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped BigOperators Classical

abbrev DegreeBoundedCyclotomicCode (N : ℕ) :=
  {u : CyclotomicExponentCode N // ∑ k : CyclotomicOrderIndex N, (u k).val*k.val.totient≤N}

noncomputable def cyclotomicProductFamilyFintype (N : ℕ) : Fintype (CyclotomicProductFamily N) :=
  Fintype.ofInjective (cyclotomicProductCode N) (cyclotomicProductCode_injective N)

/-- The complete degree-bounded product family injects into exponent vectors
with the actual degree budget, retaining every repeated factor. -/
theorem cyclotomic_product_card_le_code (N : ℕ) :
    Nat.card (CyclotomicProductFamily N)≤Nat.card (DegreeBoundedCyclotomicCode N) := by
  letI := cyclotomicProductFamilyFintype N
  let f : CyclotomicProductFamily N → DegreeBoundedCyclotomicCode N := fun P =>
    ⟨cyclotomicProductCode N P,by rw [cyclotomicProductCode_degree]; exact P.property.2⟩
  apply Nat.card_le_card_of_injective f
  intro P Q h
  exact cyclotomicProductCode_injective N (congrArg Subtype.val h)

/-- A direct weighted count of every cyclotomic product of degree at most N.
The prefactor depends only on t, not on N or on the order cutoff. -/
theorem cyclotomic_product_weighted_count (N : ℕ) (t : ℝ) (ht : 0<t) (ht1 : t<1) :
    (Nat.card (CyclotomicProductFamily N):ℝ)*t^N≤Real.exp (totientWeightBound t/(1-t)) := by
  let P := fun u : CyclotomicExponentCode N => ∑ k : CyclotomicOrderIndex N, (u k).val*k.val.totient≤N
  let w := fun (k : CyclotomicOrderIndex N) (j : Fin (N+1)) => (t^k.val.totient)^j.val
  have hw (k : CyclotomicOrderIndex N) (j : Fin (N+1)) : 0≤w k j := by dsimp [w]; positivity
  have hweight (u : CyclotomicExponentCode N) :
      (∏ k : CyclotomicOrderIndex N, w k (u k))=t^(∑ k : CyclotomicOrderIndex N, (u k).val*k.val.totient) := by
    dsimp [w]
    simp only [← pow_mul,Finset.prod_pow_eq_pow_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hcount := weighted_coordinate_word_count P w hw (t^N) (by
    intro u hu
    rw [hweight]
    exact pow_le_pow_of_le_one ht.le ht1.le hu)
  calc
    _ ≤ (Nat.card (DegreeBoundedCyclotomicCode N):ℝ)*t^N :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast cyclotomic_product_card_le_code N) (pow_nonneg ht.le N)
    _ ≤ ∏ k : CyclotomicOrderIndex N, ∑ j : Fin (N+1), w k j := hcount
    _ ≤ _ := by
      dsimp only [w]
      rw [Finset.prod_coe_sort (s:=Finset.Icc 1 (2*N^2))
        (f:=fun k : ℕ => ∑ j : Fin (N+1), (t^k.totient)^j.val)]
      exact cyclotomic_euler_product_bound N (2*N^2) t ht ht1

abbrev CyclotomicExactDegreeFamily (h : ℕ) :=
  {P : ℤ[X] // IsCyclotomicProduct P ∧ P.natDegree=h}

noncomputable def cyclotomicExactFamilyFintype (h : ℕ) : Fintype (CyclotomicExactDegreeFamily h) := by
  letI := cyclotomicProductFamilyFintype h
  exact Fintype.ofInjective (fun P : CyclotomicExactDegreeFamily h =>
    (⟨P.val,P.property.1,P.property.2.le⟩ : CyclotomicProductFamily h))
    (fun P Q he => Subtype.ext (congrArg (fun X : CyclotomicProductFamily h => X.val) he))

theorem cyclotomic_exact_weighted_count (h : ℕ) (t : ℝ) (ht : 0<t) (ht1 : t<1) :
    (Nat.card (CyclotomicExactDegreeFamily h):ℝ)*t^h≤Real.exp (totientWeightBound t/(1-t)) := by
  letI := cyclotomicProductFamilyFintype h
  letI := cyclotomicExactFamilyFintype h
  have hc : Nat.card (CyclotomicExactDegreeFamily h)≤Nat.card (CyclotomicProductFamily h) := by
    apply Nat.card_le_card_of_injective
      (fun P : CyclotomicExactDegreeFamily h => (⟨P.val,P.property.1,P.property.2.le⟩ : CyclotomicProductFamily h))
    intro P Q he
    exact Subtype.ext (congrArg (fun X : CyclotomicProductFamily h => X.val) he)
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (pow_nonneg ht.le h)).trans
    (cyclotomic_product_weighted_count h t ht ht1)

#print axioms cyclotomic_product_weighted_count
#print axioms cyclotomic_exact_weighted_count
end AiMath.Littlewood
