module

public import OdlyzkoPoonen.Polynomial.CyclotomicFactorization
public import OdlyzkoPoonen.Arithmetic.TotientOrder
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Tactic

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped BigOperators Classical

/-- One complete positive-order representation; its multiplicities will be
used only to inject actual polynomials into finite exponent vectors. -/
noncomputable def cyclotomicOrderList (P : ℤ[X]) (h : IsCyclotomicProduct P) : List ℕ :=
  Classical.choose h

theorem cyclotomicOrderList_spec (P : ℤ[X]) (h : IsCyclotomicProduct P) :
    (∀ k∈cyclotomicOrderList P h, 0<k) ∧
      P=((cyclotomicOrderList P h).map (fun k => cyclotomic k ℤ)).prod :=
  Classical.choose_spec h

theorem cyclotomic_list_degree (ks : List ℕ) (hks : ∀ k∈ks, 0<k) :
    ((ks.map (fun k => cyclotomic k ℤ)).prod).natDegree=(ks.map Nat.totient).sum := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have ht : ∀ j∈ks, 0<j := fun j hj => hks j (List.mem_cons_of_mem k hj)
    have hm : ((ks.map (fun j => cyclotomic j ℤ)).prod).Monic :=
      (show IsCyclotomicProduct ((ks.map (fun j => cyclotomic j ℤ)).prod) from ⟨ks,ht,rfl⟩).monic
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    rw [(cyclotomic.monic k ℤ).natDegree_mul hm,natDegree_cyclotomic,ih ht]

theorem totient_mem_le_list_sum (ks : List ℕ) (k : ℕ) (hk : k∈ks) :
    k.totient≤(ks.map Nat.totient).sum := by
  induction ks with
  | nil => simp at hk
  | cons j ks ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hk with rfl | hk
    · omega
    · exact (ih hk).trans (Nat.le_add_left _ _)

theorem positive_order_list_length_le (ks : List ℕ) (hks : ∀ k∈ks, 0<k) :
    ks.length≤(ks.map Nat.totient).sum := by
  have h := List.length_le_sum_of_one_le (ks.map Nat.totient) (by
    intro d hd
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hd
    exact Nat.totient_pos.mpr (hks k hk))
  simpa only [List.length_map] using h

/-- All orders used in a degree-at-most-N product lie below 2N². -/
theorem cyclotomic_orders_bounded (N : ℕ) (P : ℤ[X]) (h : IsCyclotomicProduct P)
    (hdeg : P.natDegree≤N) :
    (cyclotomicOrderList P h).toFinset⊆Finset.Icc 1 (2*N^2) := by
  obtain ⟨hpos,hprod⟩ := cyclotomicOrderList_spec P h
  intro k hk
  have hkmem := List.mem_toFinset.mp hk
  have hφ : k.totient≤N := by
    have hl := totient_mem_le_list_sum (cyclotomicOrderList P h) k hkmem
    rw [← cyclotomic_list_degree _ hpos,← hprod] at hl
    exact hl.trans hdeg
  apply Finset.mem_Icc.mpr
  refine ⟨hpos k hkmem,?_⟩
  calc
    k ≤ 2*k.totient^2 := order_le_two_totient_sq k
    _ ≤ 2*N^2 := by gcongr

end AiMath.Littlewood
