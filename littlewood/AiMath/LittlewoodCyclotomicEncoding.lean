module

public import AiMath.LittlewoodCyclotomicOrderData

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped BigOperators Classical

abbrev CyclotomicProductFamily (N : ℕ) :=
  {P : ℤ[X] // IsCyclotomicProduct P ∧ P.natDegree≤N}
abbrev CyclotomicOrderIndex (N : ℕ) := (Finset.Icc 1 (2*N^2) : Finset ℕ)
abbrev CyclotomicExponentCode (N : ℕ) := CyclotomicOrderIndex N → Fin (N+1)

noncomputable def cyclotomicProductCode (N : ℕ) (P : CyclotomicProductFamily N) : CyclotomicExponentCode N :=
  fun k => ⟨(cyclotomicOrderList P.val P.property.1).count k.val,by
    apply Nat.lt_succ_of_le
    apply (List.count_le_length).trans
    have hpos := (cyclotomicOrderList_spec P.val P.property.1).1
    have hl := positive_order_list_length_le _ hpos
    rw [← cyclotomic_list_degree _ hpos,← (cyclotomicOrderList_spec P.val P.property.1).2] at hl
    exact hl.trans P.property.2⟩

/-- The selected representation reconstructs the actual polynomial from its
count vector; no uniqueness of the chosen order list is required. -/
theorem cyclotomicProductCode_reconstruct (N : ℕ) (P : CyclotomicProductFamily N) :
    P.val=∏ k : CyclotomicOrderIndex N, (cyclotomic k.val ℤ)^(cyclotomicProductCode N P k).val := by
  change P.val=∏ k : CyclotomicOrderIndex N,
    (cyclotomic k.val ℤ)^(cyclotomicOrderList P.val P.property.1).count k.val
  rw [Finset.prod_coe_sort (s:=Finset.Icc 1 (2*N^2))
    (f:=fun k : ℕ => (cyclotomic k ℤ)^(cyclotomicOrderList P.val P.property.1).count k)]
  change P.val=∏ k∈Finset.Icc 1 (2*N^2), (cyclotomic k ℤ)^(cyclotomicOrderList P.val P.property.1).count k
  calc
    P.val = ((cyclotomicOrderList P.val P.property.1).map (fun k => cyclotomic k ℤ)).prod :=
      (cyclotomicOrderList_spec P.val P.property.1).2
    _ = ∏ k∈(cyclotomicOrderList P.val P.property.1).toFinset,
        (cyclotomic k ℤ)^(cyclotomicOrderList P.val P.property.1).count k := Finset.prod_list_map_count _ _
    _ = _ := by
      apply Finset.prod_subset (cyclotomic_orders_bounded N P.val P.property.1 P.property.2)
      intro k _hk hn
      have hnot : k∉cyclotomicOrderList P.val P.property.1 := by simpa only [List.mem_toFinset] using hn
      rw [List.count_eq_zero_of_not_mem hnot,pow_zero]

theorem cyclotomicProductCode_injective (N : ℕ) : Function.Injective (cyclotomicProductCode N) := by
  intro P Q h
  apply Subtype.ext
  rw [cyclotomicProductCode_reconstruct N P,cyclotomicProductCode_reconstruct N Q,h]

/-- The weighted sum of the exponent vector is the actual degree, with
multiplicity. -/
theorem cyclotomicProductCode_degree (N : ℕ) (P : CyclotomicProductFamily N) :
    ∑ k : CyclotomicOrderIndex N, (cyclotomicProductCode N P k).val*k.val.totient=P.val.natDegree := by
  change (∑ k : CyclotomicOrderIndex N,
    (cyclotomicOrderList P.val P.property.1).count k.val*k.val.totient)=P.val.natDegree
  rw [Finset.sum_coe_sort (s:=Finset.Icc 1 (2*N^2))
    (f:=fun k : ℕ => (cyclotomicOrderList P.val P.property.1).count k*k.totient)]
  change (∑ k∈Finset.Icc 1 (2*N^2), (cyclotomicOrderList P.val P.property.1).count k*k.totient)=P.val.natDegree
  have he := Finset.sum_list_map_count (cyclotomicOrderList P.val P.property.1) Nat.totient
  simp only [nsmul_eq_mul,Nat.cast_id] at he
  have hpos := (cyclotomicOrderList_spec P.val P.property.1).1
  rw [← cyclotomic_list_degree _ hpos,← (cyclotomicOrderList_spec P.val P.property.1).2] at he
  calc
    _ = ∑ k∈(cyclotomicOrderList P.val P.property.1).toFinset,
        (cyclotomicOrderList P.val P.property.1).count k*k.totient := by
      symm
      apply Finset.sum_subset (cyclotomic_orders_bounded N P.val P.property.1 P.property.2)
      intro k _hk hn
      have hnot : k∉cyclotomicOrderList P.val P.property.1 := by simpa only [List.mem_toFinset] using hn
      rw [List.count_eq_zero_of_not_mem hnot,zero_mul]
    _ = _ := he.symm

#print axioms cyclotomicProductCode_injective
#print axioms cyclotomicProductCode_degree
end AiMath.Littlewood
