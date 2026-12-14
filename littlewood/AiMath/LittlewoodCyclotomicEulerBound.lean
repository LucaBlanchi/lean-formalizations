module

public import AiMath.LittlewoodTotientWeights
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

namespace AiMath.Littlewood
open scoped BigOperators Classical

/-- A geometric-series factor is controlled uniformly in its truncation.
For cyclotomic orders d is a positive totient. -/
theorem cyclotomic_geometric_factor_bound (N d : ℕ) (hd : 0<d) (t : ℝ)
    (ht : 0<t) (ht1 : t<1) :
    (∑ j : Fin (N+1), (t^d)^j.val) ≤ Real.exp (t^d/(1-t)) := by
  let r := t^d
  have hr0 : 0≤r := pow_nonneg ht.le d
  have hrt : r≤t := by
    have h := pow_le_pow_of_le_one ht.le ht1.le hd
    simpa only [pow_one] using h
  have hr1 : 0<1-r := by linarith
  have htpos : 0<1-t := by linarith
  have hsum : (∑ j : Fin (N+1), r^j.val)≤1/(1-r) := by
    rw [← Finset.sum_range (fun j => r^j)]
    apply (le_div_iff₀ hr1).mpr
    rw [geom_sum_mul_neg]
    nlinarith [pow_nonneg hr0 (N+1)]
  calc
    _ ≤ 1/(1-r) := hsum
    _ = 1+r/(1-r) := by field_simp; ring
    _ ≤ 1+r/(1-t) := add_le_add (le_refl _)
      (div_le_div_of_nonneg_left hr0 htpos (by linarith))
    _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp (r/(1-t))

/-- All Euler factors together have one finite bound independent of the
polynomial degree and the maximum permitted cyclotomic order. -/
theorem cyclotomic_euler_product_bound (N M : ℕ) (t : ℝ) (ht : 0<t) (ht1 : t<1) :
    (∏ k∈Finset.Icc 1 M, ∑ j : Fin (N+1), (t^k.totient)^j.val) ≤
      Real.exp (totientWeightBound t/(1-t)) := by
  calc
    _ ≤ ∏ k∈Finset.Icc 1 M, Real.exp (t^k.totient/(1-t)) := by
      apply Finset.prod_le_prod₀
      · intro k _
        exact Finset.sum_nonneg (fun j _ => pow_nonneg (pow_nonneg ht.le _) _)
      · intro k hk
        apply cyclotomic_geometric_factor_bound N k.totient _ t ht ht1
        exact Nat.totient_pos.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
    _ = Real.exp ((∑ k∈Finset.Icc 1 M, t^k.totient)/(1-t)) := by
      rw [← Real.exp_sum,Finset.sum_div]
    _ ≤ _ := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (sum_totient_weight_le M t ht.le ht1) (by linarith))

#print axioms cyclotomic_euler_product_bound
end AiMath.Littlewood
