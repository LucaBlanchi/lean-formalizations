module

public import Matrices.FrobCube
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section


namespace Matrices
open Matrix Finset

theorem product_entry_bound {ι κ τ : Type*} [Fintype κ]
    (A : Matrix ι κ ℝ) (B : Matrix κ τ ℝ) {a b : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hA : ∀ i j, |A i j| ≤ a) (hB : ∀ i j, |B i j| ≤ b) (i j) :
    |(A*B) i j| ≤ Fintype.card κ * a*b := by
  calc
    _ ≤ ∑ k, |A i k * B k j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : κ, a*b := sum_le_sum fun k _ => by
      rw [abs_mul]
      exact mul_le_mul (hA i k) (hB k j) (abs_nonneg _) ha
    _ = _ := by simp [mul_assoc]

theorem triple_entry_bound {n : ℕ} (G A H : Matrix (Fin n) (Fin n) ℝ)
    {d T e : ℝ} (hd : 0 ≤ d) (hT : 0 ≤ T) (he : 0 ≤ e)
    (hG : ∀ i j, |G i j| ≤ d) (hA : ∀ i j, |A i j| ≤ T)
    (hH : ∀ i j, |H i j| ≤ e) (i j) :
    |(G*A*H) i j| ≤ (n:ℝ)^2*d*e*T := by
  have h := product_entry_bound (G*A) H (by positivity) he
    (product_entry_bound G A hd hT hG hA) hH i j
  simp only [Fintype.card_fin] at h
  exact h.trans (le_of_eq (by ring))
end Matrices
