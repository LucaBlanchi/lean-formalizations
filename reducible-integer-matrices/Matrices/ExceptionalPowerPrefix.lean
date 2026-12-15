module

public import Matrices.ExceptionalNewton

@[expose] public section

namespace Matrices

open Finset MvPolynomial

variable {ι K : Type*} [Fintype ι] [Field K]

noncomputable def exceptionalRootProduct (x : ι → K) :=
  ∏ i, (Polynomial.X - Polynomial.C (x i))

lemma exceptional_root_coeff (x : ι → K) {j : ℕ} (hj : j ≤ Fintype.card ι) :
    (exceptionalRootProduct x).coeff (Fintype.card ι - j) =
      (-1)^j * (univ.val.map x).esymm j := by
  let s := univ.val.map x
  have hs : s.card = Fintype.card ι := by simp [s]
  have hh := Multiset.prod_X_sub_C_coeff s
    (show Fintype.card ι - j ≤ s.card by omega)
  rw [hs, Nat.sub_sub_self hj] at hh
  simpa only [s,Multiset.map_map,Function.comp_def,exceptionalRootProduct,Finset.prod] using hh

theorem exceptional_power_prefix (x y : ι → K) (r : ℕ) (hr : r ≤ Fintype.card ι)
    (h : ∀ j ≤ r, (exceptionalRootProduct x).coeff (Fintype.card ι - j) =
      (exceptionalRootProduct y).coeff (Fintype.card ι - j)) :
    ∀ j, 1 ≤ j → j ≤ r → ∑ i, x i ^ j = ∑ i, y i ^ j := by
  have he (j : ℕ) (hj : j ≤ r) : (univ.val.map x).esymm j = (univ.val.map y).esymm j := by
    have hh := h j hj
    rw [exceptional_root_coeff x (hj.trans hr), exceptional_root_coeff y (hj.trans hr)] at hh
    exact mul_left_cancel₀ (by simp) hh
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro h1 h2
    have hx := congrArg (aeval x) (psum_eq_mul_esymm_sub_sum ι K j h1)
    have hy := congrArg (aeval y) (psum_eq_mul_esymm_sub_sum ι K j h1)
    simp only [psum, map_sum, map_pow, aeval_X, map_sub, map_mul, map_natCast, map_neg, map_one,
      aeval_esymm_eq_multiset_esymm] at hx hy
    rw [hx, hy, he j h2]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    obtain ⟨ha',ha''⟩ := mem_filter.mp ha
    obtain ⟨ha1,ha2⟩ := ha''
    have ha3 := mem_antidiagonal.mp ha'
    rw [he a.1 (by omega), ih a.2 (by omega) (by omega) (by omega)]

end Matrices
