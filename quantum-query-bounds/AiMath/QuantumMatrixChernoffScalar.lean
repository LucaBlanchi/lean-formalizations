module

public import Mathlib.Tactic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators

private theorem mixed_power_pair (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (j k : ℕ) :
    a^j*b^k + a^k*b^j ≤ a^(j+k)+b^(j+k) := by
  have h : 0≤(a^j-b^j)*(a^k-b^k) := by
    rcases le_total a b with hab | hba
    · have h1 := pow_le_pow_left₀ ha hab j
      have h2 := pow_le_pow_left₀ ha hab k
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1) (sub_nonpos.mpr h2)
    · have h1 := pow_le_pow_left₀ hb hba j
      have h2 := pow_le_pow_left₀ hb hba k
      exact mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  rw [pow_add,pow_add]
  nlinarith

/-- The divided difference of an odd power is at most the arithmetic mean
of its endpoint derivatives. This is the scalar input to the trace mean-value inequality. -/
theorem odd_power_divided_difference_bound (a b : ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range (2*k+1), a^j*b^(2*k-j)) ≤
      (2*k+1:ℝ)/2 * (a^(2*k)+b^(2*k)) := by
  let d := 2*k
  have he (x : ℝ) : |x|^d = x^d := by simp [d,pow_mul]
  have h (j : ℕ) (hj : j∈Finset.range (d+1)) :
      a^j*b^(d-j)+a^(d-j)*b^j ≤ a^d+b^d := by
    have hjd : j≤d := by simp only [Finset.mem_range] at hj; omega
    calc
      _ ≤ |a|^j*|b|^(d-j)+|a|^(d-j)*|b|^j := by
        apply add_le_add
        · simpa [abs_mul,abs_pow] using le_abs_self (a^j*b^(d-j))
        · simpa [abs_mul,abs_pow] using le_abs_self (a^(d-j)*b^j)
      _ ≤ |a|^(j+(d-j))+|b|^(j+(d-j)) := mixed_power_pair _ _ (abs_nonneg _) (abs_nonneg _) _ _
      _ = _ := by rw [Nat.add_sub_of_le hjd,he,he]
  have hs := Finset.sum_le_sum h
  have hr : (∑ j ∈ Finset.range (d+1), a^(d-j)*b^j) =
      ∑ j ∈ Finset.range (d+1), a^j*b^(d-j) := by
    calc
      _ = ∑ j ∈ Finset.range (d+1), a^(d+1-1-j)*b^(d-(d+1-1-j)) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjd : j≤d := by simp only [Finset.mem_range] at hj; omega
        simp [Nat.sub_sub_self hjd]
      _ = _ := Finset.sum_range_reflect (fun j => a^j*b^(d-j)) (d+1)
  rw [Finset.sum_add_distrib,hr] at hs
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
  dsimp [d] at hs
  push_cast at hs
  linarith

/-- Scalar polynomial mean-value inequality needed by matrix exchangeable pairs. -/
theorem odd_power_mean_value (a b : ℝ) (k : ℕ) :
    (a-b)*(a^(2*k+1)-b^(2*k+1)) ≤
      (2*k+1:ℝ)/2 * (a-b)^2*(a^(2*k)+b^(2*k)) := by
  have hid := (Commute.all a b).mul_geom_sum₂ (2*k+1)
  have hk := odd_power_divided_difference_bound a b k
  have hh := mul_le_mul_of_nonneg_left hk (sq_nonneg (a-b))
  simp only [Nat.add_sub_cancel] at hid
  rw [← hid]
  nlinarith [hh]

#print axioms odd_power_mean_value
end AiMath.Quantum
