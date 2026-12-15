module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section


namespace Matrices

/-- Solve one column by back substitution. The bound is uniform for all
unit upper triangular matrices whose entries have absolute value at most one. -/
theorem unit_inverse_bound {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ i, U i i = 1) (hlower : ∀ i j, j < i → U i j = 0)
    (habs : ∀ i j, |U i j| ≤ 1) (hinv : U * V = 1) (i j : Fin n) :
    |V i j| ≤ (n + 1 : ℝ)^n := by
  suffices aux : ∀ d : ℕ, ∀ a : Fin n, n ≤ a.val + d →
      |V a j| ≤ (n + 1 : ℝ)^d from aux n i (by omega)
  intro d
  induction d with
  | zero => intro a ha; omega
  | succ d ih =>
    intro a ha
    let s := (Finset.univ : Finset (Fin n)).erase a
    have hterm : ∀ b ∈ s, |U a b * V b j| ≤ (n + 1 : ℝ)^d := by
      intro b hb
      have hne := (Finset.mem_erase.mp hb).1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [hlower a b hlt, zero_mul, abs_zero]
        positivity
      · rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (habs a b)).trans (ih b (by omega))
    have hsum : |∑ b ∈ s, U a b * V b j| ≤ (n : ℝ) * (n + 1 : ℝ)^d := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hs : s.card ≤ n := by simpa using Finset.card_le_univ s
      exact_mod_cast hs
    have heq : V a j + ∑ b ∈ s, U a b * V b j = (1 : Matrix (Fin n) (Fin n) ℝ) a j := by
      calc
        _ = (U * V) a j := by
          rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), hdiag, one_mul]
        _ = _ := by rw [hinv]
    have hone : |(1 : Matrix (Fin n) (Fin n) ℝ) a j| ≤ 1 := by
      rw [Matrix.one_apply]
      split <;> simp
    rw [eq_sub_of_add_eq heq, pow_succ]
    refine (abs_sub _ _).trans ?_
    have hpow : 1 ≤ (n + 1 : ℝ)^d := one_le_pow₀ (by simp)
    linarith

end Matrices
