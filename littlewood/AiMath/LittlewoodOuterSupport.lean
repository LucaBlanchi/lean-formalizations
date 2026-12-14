module

public import AiMath.LittlewoodSparseReversal

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped Classical

/-- Pairs of exposed indices where at least one end of p is nonzero. -/
noncomputable def outerBad (p : ℤ[X]) (N m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 m).filter (fun j => p.coeff j≠0 ∨ (reflect N p).coeff j≠0)

/-- All other nonzero coefficients lie in the unexposed middle interval.
The zero endpoints are accounted for separately, including cancellation
which lowers the actual degree below N. -/
theorem support_subset_outer_middle (p : ℤ[X]) (N m : ℕ)
    (hdeg : p.natDegree≤N) (hmid : 2*m<N) (h0 : p.coeff 0=0) (hN : p.coeff N=0) :
    p.support ⊆ (outerBad p N m ∪ (outerBad p N m).image (fun j => N-j)) ∪
      Finset.Icc (m+1) (N-m-1) := by
  intro i hi
  have hnz : p.coeff i≠0 := mem_support_iff.mp hi
  have hiN : i≤N := (le_natDegree_of_ne_zero hnz).trans hdeg
  have hi0 : 0 < i := by
    by_contra h
    have heq : i=0 := by omega
    exact hnz (heq.symm ▸ h0)
  have hilast : i < N := by
    by_contra h
    have heq : i=N := by omega
    exact hnz (heq.symm ▸ hN)
  by_cases hlo : i≤m
  · apply Finset.mem_union.mpr
    left
    apply Finset.mem_union.mpr
    left
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hlo⟩,Or.inl hnz⟩
  · by_cases hhi : N-m ≤ i
    · apply Finset.mem_union.mpr
      left
      apply Finset.mem_union.mpr
      right
      apply Finset.mem_image.mpr
      refine ⟨N-i,?_,by omega⟩
      apply Finset.mem_filter.mpr
      constructor
      · exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      · apply Or.inr
        have hr : (reflect N p).coeff (N-i)=p.coeff i := by
          rw [coeff_reflect, revAt_le (by omega)]
          congr 1
          omega
        rwa [hr]
    · apply Finset.mem_union.mpr
      right
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩

/-- Precise support count underlying the few-active-step alternative. -/
theorem support_card_le_outer_middle (p : ℤ[X]) (N m : ℕ)
    (hdeg : p.natDegree≤N) (hmid : 2*m<N) (h0 : p.coeff 0=0) (hN : p.coeff N=0) :
    p.support.card≤2*(outerBad p N m).card+(N-2*m-1) := by
  have hcard := Finset.card_le_card (support_subset_outer_middle p N m hdeg hmid h0 hN)
  have hsum := Finset.card_union_le
    (outerBad p N m ∪ (outerBad p N m).image (fun j => N-j))
    (Finset.Icc (m+1) (N-m-1))
  have houter := Finset.card_union_le (outerBad p N m)
    ((outerBad p N m).image (fun j => N-j))
  have himage := Finset.card_image_le (s:=outerBad p N m) (f:=fun j => N-j)
  have hmiddle : (Finset.Icc (m+1) (N-m-1)).card=N-2*m-1 := by
    rw [Nat.card_Icc]
    omega
  rw [hmiddle] at hsum
  omega

#print axioms support_card_le_outer_middle
end AiMath.Littlewood
