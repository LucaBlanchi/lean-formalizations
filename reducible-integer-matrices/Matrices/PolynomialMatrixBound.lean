module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section


namespace Matrices
open Polynomial Finset

variable {n d : ℕ} {T C : ℝ} {A : Matrix (Fin n) (Fin n) ℤ}

theorem matrix_power_entry_bound (hT : 0 ≤ T) (hA : ∀ i j, |(A i j : ℝ)| ≤ T)
    (k : ℕ) (i j : Fin n) : |((A ^ k) i j : ℝ)| ≤ (n : ℝ) ^ k * T ^ k := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split <;> simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Int.cast_sum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin n, ((n : ℝ) ^ k * T ^ k) * T := by
        apply Finset.sum_le_sum
        intro a _
        rw [Int.cast_mul, abs_mul]
        exact mul_le_mul (ih i a) (hA a j) (abs_nonneg _) (by positivity)
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, pow_succ, pow_succ]
        ring

/-- A polynomial of weighted size C at scale T gives entries of order T^d. -/
theorem polynomial_matrix_entry_bound (hT : 0 ≤ T) (hA : ∀ i j, |(A i j : ℝ)| ≤ T)
    {f : ℤ[X]} (hd : f.natDegree ≤ d)
    (hf : ∀ k ≤ d, |(f.coeff k : ℝ)| ≤ C * T ^ (d - k)) (i j : Fin n) :
    |((aeval A f) i j : ℝ)| ≤ ((d : ℝ) + 1) * C * (max 1 (n : ℝ)) ^ d * T ^ d := by
  have hc : 0 ≤ C := by simpa using (abs_nonneg _).trans (hf d le_rfl)
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hd) A, Matrix.sum_apply, Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let N := max 1 (n : ℝ)
  have hn : 1 ≤ N := le_max_left _ _
  calc
    _ ≤ ∑ _ ∈ Finset.range (d + 1), C * N ^ d * T ^ d := by
      apply Finset.sum_le_sum
      intro k hk
      have hkd := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, abs_mul]
      have hnk : (n : ℝ) ^ k ≤ N ^ d :=
        (pow_le_pow_left₀ (Nat.cast_nonneg n) (le_max_right 1 _) k).trans
          (pow_le_pow_right₀ hn hkd)
      refine (mul_le_mul (hf k hkd) (matrix_power_entry_bound hT hA k i j)
        (abs_nonneg _) (by positivity)).trans ?_
      calc
        _ ≤ C * T ^ (d - k) * (N ^ d * T ^ k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnk (by positivity)) (by positivity)
        _ = C * N ^ d * (T ^ (d - k) * T ^ k) := by ring
        _ = _ := by rw [← pow_add, Nat.sub_add_cancel hkd]
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]
      unfold N
      ring

end Matrices
