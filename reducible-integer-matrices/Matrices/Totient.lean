module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section


open Finset
namespace Matrices

/-- A lower bound for the weighted denominator sum in the flag construction. -/
theorem harmonic_le_totient_weight (Q : ℕ) :
    (∑ n ∈ Icc 1 Q, (1 : ℝ) / n) ≤
      (∑ d ∈ Icc 1 Q, (Nat.totient d : ℝ) / (d : ℝ)^2) * 2 := by
  have split (n : ℕ) (hn : n ∈ Icc 1 Q) :
      (1 : ℝ) / n = ∑ d ∈ Icc 1 Q, if d ∣ n then
        (Nat.totient d : ℝ) / (n : ℝ)^2 else 0 := by
    obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
    have hn' : 0 < n := hn₁
    have hd : (Icc 1 Q).filter (· ∣ n) = n.divisors := by
      ext d
      rw [mem_filter, mem_Icc, Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2, hn'.ne'⟩, fun h =>
        ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn', (Nat.le_of_dvd hn' h.1).trans hn₂⟩, h.1⟩⟩
    rw [← sum_filter, hd, ← sum_div, ← Nat.cast_sum, Nat.sum_totient]
    have hnR : (n : ℝ) ≠ 0 := by positivity
    field_simp
  rw [sum_congr rfl split, sum_comm, sum_mul]
  refine sum_le_sum fun d hd => ?_
  have hd' : 0 < d := (mem_Icc.mp hd).1
  let f (k : ℕ) := (Nat.totient d : ℝ) / (d : ℝ)^2 * (1 / (k : ℝ)^2)
  calc
    _ ≤ ∑ n ∈ Icc 1 Q, ∑ k ∈ Icc 1 Q, if d * k = n then f k else 0 := by
      refine sum_le_sum fun n hn => ?_
      split
      next h =>
        obtain ⟨k, rfl⟩ := h
        have hn' : 0 < d * k := (mem_Icc.mp hn).1
        have hk : k ∈ Icc 1 Q := mem_Icc.mpr
          ⟨Nat.pos_of_dvd_of_pos (dvd_mul_left k d) hn',
            (Nat.le_of_dvd hn' (dvd_mul_left k d)).trans (mem_Icc.mp hn).2⟩
        calc
          _ = f k := by simp only [f, Nat.cast_mul, mul_pow, div_eq_mul_inv, mul_inv]; ring
          _ ≤ _ := by
            have hh := single_le_sum (f := fun i => if d * i = d * k then f i else 0)
              (fun i _ => by unfold f; split <;> positivity) hk
            simpa using hh
      next => exact sum_nonneg fun i _ => by unfold f; split <;> positivity
    _ ≤ ∑ k ∈ Icc 1 Q, f k := by
      rw [sum_comm]
      refine sum_le_sum fun k _ => ?_
      rw [sum_ite_eq]
      split
      · exact le_rfl
      · unfold f; positivity
    _ ≤ _ := by
      unfold f
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      let g (n : ℕ) := (2 : ℝ) / n
      calc
        _ ≤ ∑ k ∈ Icc 1 Q, (g k - g (k+1)) := by
          refine sum_le_sum fun k hk => ?_
          have h : (1 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
          have h' : (0 : ℝ) < k := by linarith
          unfold g
          push_cast
          field_simp
          linarith
        _ ≤ 2 := by
          have ht := sum_Icc_sub ((mem_Icc.mp hd).1.trans (mem_Icc.mp hd).2) g
          rw [sum_sub_distrib] at ht ⊢
          have hg : 0 ≤ g (Q+1) := by unfold g; positivity
          have hg1 : g 1 = 2 := by simp [g]
          linarith

end Matrices
