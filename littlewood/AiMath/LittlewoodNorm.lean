module

public import Mathlib.Tactic

@[expose] public section

namespace AiMath.Littlewood
/-- Every coefficient congruent to two modulo four spends at least four
units of squared norm beyond the minimum forced by its parity. -/
theorem square_parity_cost (z : ℤ) :
    (if z % 2 = 0 then 0 else 1) +
      (if z % 4 = 2 then 4 else 0) ≤ z*z := by
  split_ifs with h2 h4 h4
  · have hh : z ≤ -2 ∨ 2 ≤ z := by omega
    rcases hh with hh | hh <;> nlinarith
  · nlinarith [sq_nonneg z]
  · omega
  · have hh : z ≤ -1 ∨ 1 ≤ z := by omega
    rcases hh with hh | hh <;> nlinarith

/-- An odd coefficient outside the sign alphabet spends at least eight
additional units. This is the source of the 9E/8 support bound. -/
theorem square_odd_cost (z : ℤ) :
    (if z % 2 = 0 then 0 else 1) +
      (if z % 2 ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1 then 8 else 0) ≤ z*z := by
  split_ifs with h2 hb hb
  · exact False.elim (hb.1 h2)
  · nlinarith [sq_nonneg z]
  · have hh : z ≤ -3 ∨ 3 ≤ z := by omega
    rcases hh with hh | hh <;> nlinarith
  · have hh : z ≤ -1 ∨ 1 ≤ z := by omega
    rcases hh with hh | hh <;> nlinarith

open scoped BigOperators
/-- The norm budget behind the first inequality of (2.4), with exact finite
counts. It applies to every integer sequence, not only polynomial competitors. -/
theorem even_coefficient_budget {ι : Type*} [Fintype ι] (z : ι → ℤ)
    (hn : ∑ i, z i*z i = (Fintype.card ι : ℤ)) :
    4 * ((Finset.univ.filter (fun i => z i % 4 = 2)).card : ℤ) ≤
      ((Finset.univ.filter (fun i => z i % 2 = 0)).card : ℤ) := by
  classical
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => square_parity_cost (z i))
  rw [hn] at hs
  simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero,
    zero_add, Finset.sum_const, nsmul_eq_mul, mul_one] at hs
  have hc := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset ι)) (fun i => z i % 2 = 0)
  have hcZ : ((Finset.univ.filter (fun i => z i % 2 = 0)).card : ℤ) +
      ((Finset.univ.filter (fun i => ¬ z i % 2 = 0)).card : ℤ) =
      (Fintype.card ι : ℤ) := by exact_mod_cast hc
  omega
theorem square_exceptional_cost (z : ℤ) :
    8*(if z=1 ∨ z= -1 then 0 else 1) ≤
      9*(if z % 2 = 0 then 1 else 0)+z*z-1 := by
  by_cases hs : z=1 ∨ z= -1
  · rcases hs with hs | hs <;> subst z <;> norm_num
  · simp only [hs, reduceIte]
    by_cases he : z % 2 = 0
    · simp only [he, reduceIte]
      nlinarith [sq_nonneg z]
    · simp only [he, reduceIte]
      have hz : z ≤ -3 ∨ 3 ≤ z := by omega
      rcases hz with hz | hz <;> nlinarith

/-- The second norm estimate (2.4), with no division or rounding. -/
theorem exceptional_coefficient_budget {ι : Type*} [Fintype ι] (z : ι → ℤ)
    (hn : ∑ i, z i*z i = (Fintype.card ι : ℤ)) :
    8 * ((Finset.univ.filter (fun i => ¬(z i=1 ∨ z i= -1))).card : ℤ) ≤
      9 * ((Finset.univ.filter (fun i => z i % 2 = 0)).card : ℤ) := by
  classical
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => square_exceptional_cost (z i))
  simp only [mul_ite, mul_zero, mul_one, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero,
    zero_add, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one] at hs
  rw [hn, Finset.card_univ] at hs
  nlinarith
#print axioms exceptional_coefficient_budget
#print axioms even_coefficient_budget
#print axioms square_parity_cost
#print axioms square_odd_cost
end AiMath.Littlewood
