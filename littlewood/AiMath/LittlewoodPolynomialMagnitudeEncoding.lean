module

public import AiMath.LittlewoodSupportMagnitudeData
public import AiMath.LittlewoodSparsePolynomialCount
public import AiMath.LittlewoodSparseMagnitude
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped BigOperators Classical

abbrev MagnitudeBoundedPolynomial (N s M : ℕ) := {D : ℤ[X] //
  D.natDegree≤N ∧ D.support.card=s ∧ (∑ j ∈ D.support,(D.coeff j).natAbs)≤M}

def coefficientWindowSupport (D : ℤ[X]) (N : ℕ) : Finset (Fin (N+1)) :=
  Finset.univ.filter (fun i => D.coeff i.val≠0)

theorem coefficientWindowSupport_card (D : ℤ[X]) (N : ℕ) (hd : D.natDegree≤N) :
    (coefficientWindowSupport D N).card=D.support.card := by
  rw [coefficientWindowSupport,Finset.card_filter]
  convert window_activity_sum_eq_support D N hd using 1
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp_all

theorem coefficientWindowSupport_sum (D : ℤ[X]) (N : ℕ) (hd : D.natDegree≤N) :
    (∑ i : coefficientWindowSupport D N,(D.coeff i.val.val).natAbs)=
      ∑ j ∈ D.support,(D.coeff j).natAbs := by
  calc
    _ = ∑ i ∈ coefficientWindowSupport D N,(D.coeff i.val).natAbs := by
      exact Finset.sum_attach (coefficientWindowSupport D N)
        (fun i : Fin (N+1) => (D.coeff i.val).natAbs)
    _ = ∑ i : Fin (N+1),(D.coeff i.val).natAbs := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have : D.coeff i.val=0 := by simpa [coefficientWindowSupport] using hi
      simp [this]
    _ = ∑ j ∈ Finset.range (N+1),(D.coeff j).natAbs :=
      Fin.sum_univ_eq_sum_range (fun j => (D.coeff j).natAbs) (N+1)
    _ = _ := by
      symm
      apply Finset.sum_subset
      · intro j hj
        exact Finset.mem_range.mpr (by have := (le_natDegree_of_ne_zero (mem_support_iff.mp hj)).trans hd; omega)
      · intro j _ hj
        simp [notMem_support_iff.mp hj]

noncomputable def encodeMagnitudeBoundedPolynomial (N s M : ℕ)
    (D : MagnitudeBoundedPolynomial N s M) : SupportMagnitudeData (N+1) s M := by
  let T := coefficientWindowSupport D.val N
  have hT : T.card=s := (coefficientWindowSupport_card D.val N D.property.1).trans D.property.2.1
  let e : T ≃ Fin s := T.equivFinOfCardEq hT
  have hsum : (∑ i : Fin s,(D.val.coeff (e.symm i).val.val).natAbs)≤M := by
    rw [e.symm.sum_comp (fun j : T => (D.val.coeff j.val.val).natAbs)]
    rw [coefficientWindowSupport_sum D.val N D.property.1]
    exact D.property.2.2
  let a : Fin s → Fin (M+1) := fun i =>
    ⟨(D.val.coeff (e.symm i).val.val).natAbs, by
      have hh := Finset.single_le_sum (f:=fun i => (D.val.coeff (e.symm i).val.val).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega⟩
  refine ⟨⟨T,hT⟩,(fun i => decide (D.val.coeff i.val.val<0)),⟨a,?_,hsum⟩⟩
  intro i
  apply Int.natAbs_pos.mpr
  exact (Finset.mem_filter.mp (e.symm i).property).2

noncomputable def decodeSupportMagnitudeData (N s M : ℕ)
    (c : SupportMagnitudeData N s M) (j : Fin N) : ℤ :=
  if h : j∈c.1.val then
    let i := c.1.val.equivFinOfCardEq c.1.property ⟨j,h⟩
    if c.2.1 ⟨j,h⟩ then -((c.2.2.val i).val:ℤ) else ((c.2.2.val i).val:ℤ)
  else 0

theorem decode_encodeMagnitudeBoundedPolynomial (N s M : ℕ)
    (D : MagnitudeBoundedPolynomial N s M) (j : Fin (N+1)) :
    decodeSupportMagnitudeData (N+1) s M (encodeMagnitudeBoundedPolynomial N s M D) j=
      D.val.coeff j.val := by
  by_cases hj : D.val.coeff j.val=0
  · simp [decodeSupportMagnitudeData,encodeMagnitudeBoundedPolynomial,
      coefficientWindowSupport,hj]
  · have hm : j∈coefficientWindowSupport D.val N := by
      simp [coefficientWindowSupport,hj]
    dsimp only [decodeSupportMagnitudeData,encodeMagnitudeBoundedPolynomial]
    rw [dite_eq_left hm]
    simp only [Equiv.symm_apply_apply,decide_eq_true_eq,Int.natCast_natAbs]
    split_ifs with h
    · rw [abs_of_neg h]
      omega
    · rw [abs_of_nonneg (le_of_not_gt h)]

theorem encodeMagnitudeBoundedPolynomial_injective (N s M : ℕ) :
    Function.Injective (encodeMagnitudeBoundedPolynomial N s M) := by
  intro D E he
  apply Subtype.ext
  ext j
  by_cases hj : j<N+1
  · have hh := congrArg (fun c => decodeSupportMagnitudeData (N+1) s M c ⟨j,hj⟩) he
    simpa only [decode_encodeMagnitudeBoundedPolynomial] using hh
  · rw [coeff_eq_zero_of_natDegree_lt (by have := D.property.1; omega),
      coeff_eq_zero_of_natDegree_lt (by have := E.property.1; omega)]

theorem magnitude_bounded_polynomial_count (N s M : ℕ) :
    Nat.card (MagnitudeBoundedPolynomial N s M) ≤ (N+1).choose s*2^s*M.choose s := by
  haveI : Fintype (MagnitudeBoundedPolynomial N s M) :=
    Fintype.ofInjective _ (encodeMagnitudeBoundedPolynomial_injective N s M)
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_le_of_injective _ (encodeMagnitudeBoundedPolynomial_injective N s M)).trans
    (support_magnitude_data_card_le (N+1) s M)

#print axioms magnitude_bounded_polynomial_count
end AiMath.Littlewood
