module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Order

@[expose] public section


open Finset
namespace Matrices

theorem pair_product {ι M : Type*} [Fintype ι] [LinearOrder ι] [CommMonoid M]
    (f : ι → ι → M) :
    (∏ i, ∏ j, f i j) =
      (∏ i, f i i) * ∏ i, ∏ j with i < j, (f i j * f j i) := by
  let g (i j : ι) := if i < j then f i j else 1
  let h (i j : ι) := if i < j then f j i else 1
  have he (i j : ι) : f i j =
      (if i = j then f i j else 1) * (g i j * h j i) := by
    rcases lt_trichotomy i j with hij|rfl|hji
    · simp [g,h,hij,hij.ne,not_lt.mpr hij.le]
    · simp [g,h]
    · simp [g,h,hji,hji.ne',not_lt.mpr hji.le]
  calc
    _ = ∏ i, ∏ j, ((if i = j then f i j else 1) * (g i j * h j i)) :=
      prod_congr rfl fun i _ => prod_congr rfl fun j _ => he i j
    _ = _ := by
      simp only [prod_mul_distrib, prod_ite_eq, mem_univ, ite_true]
      rw [prod_comm (f := fun i j => h j i)]
      simp only [prod_filter, g, h]

end Matrices
