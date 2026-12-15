module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

@[expose] public section


namespace Matrices

open Finset

/-- §2. Keep the adjacent gaps and bound each more distant factor by M. -/
theorem gap_product_le {n : ℕ} {a : Fin n → ℝ} {M T : ℝ} (hT : 1 ≤ T)
    (hM : 1 ≤ M) (ha : ∀ i, 0 < a i) (hr : ∀ i j, i < j → a i / a j ≤ M) :
    (∏ i, ∏ j with i < j, max T⁻¹ (a i / a j)) ≤
      M ^ (n^2) * ∏ i, ∏ j with j.val = i.val + 1, max T⁻¹ (a i / a j) := by
  let f (i j : Fin n) := max T⁻¹ (a i / a j)
  have hn (i j : Fin n) : 0 ≤ f i j :=
    (div_nonneg (ha i).le (ha j).le).trans (le_max_right ..)
  have hstep (i j : Fin n) :
      (if i < j then f i j else 1) ≤ M * (if j.val = i.val + 1 then f i j else 1) := by
    by_cases h : j.val = i.val + 1
    · have hlt : i < j := by omega
      rw [ite_eq_left h, ite_eq_left hlt]
      exact le_mul_of_one_le_left (hn i j) hM
    rw [ite_eq_right h, mul_one]
    split
    · exact max_le ((inv_le_one_of_one_le₀ hT).trans hM) (hr i j ‹i < j›)
    · exact hM
  have hp (i j : Fin n) : 0 ≤ (if i < j then f i j else 1) := by
    split
    · exact hn i j
    · exact zero_le_one
  have H := prod_le_prod₀ (s := univ)
    (fun i _ => prod_nonneg (s := univ) (fun j _ => hp i j))
    (fun i _ => prod_le_prod₀ (s := univ) (fun j _ => hp i j) (fun j _ => hstep i j))
  simpa only [prod_filter, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    ← pow_mul, sq, f] using H

/-- Reindex adjacent pairs by the n gaps between n+1 consecutive columns. -/
theorem adjacent_product {n : ℕ} (f : Fin (n+1) → Fin (n+1) → ℝ) :
    (∏ i, ∏ j with j.val = i.val + 1, f i j) = ∏ i : Fin n, f i.castSucc i.succ := by
  rw [Fin.prod_univ_castSucc]
  have hlast : (univ.filter fun j : Fin (n+1) => j.val = (Fin.last n).val + 1) = ∅ := by
    ext j
    simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, Fin.val_last]
    omega
  rw [hlast, prod_empty, mul_one]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_eq_single i.succ]
  · intro j hj hne
    exact False.elim (hne (Fin.ext (mem_filter.mp hj).2))
  · simp

theorem gap_product_le_adjacent {n : ℕ} {a : Fin (n+1) → ℝ} {M T : ℝ} (hT : 1 ≤ T)
    (hM : 1 ≤ M) (ha : ∀ i, 0 < a i) (hr : ∀ i j, i < j → a i / a j ≤ M) :
    (∏ i, ∏ j with i < j, max T⁻¹ (a i / a j)) ≤
      M ^ ((n+1)^2) * ∏ i : Fin n, max T⁻¹ (a i.castSucc / a i.succ) := by
  rw [← adjacent_product (fun i j => max T⁻¹ (a i / a j))]
  exact gap_product_le hT hM ha hr

end Matrices
