module

public import Mathlib.Tactic.Linarith

@[expose] public section


namespace Matrices

variable {k l n : ℕ}

/-- The product is smallest when one of the block sizes is two. -/
theorem split_product_ge (hk : 2 ≤ k) (hl : 2 ≤ l) (hn : n = k + l) :
    2 * (n - 2) ≤ k * l := by
  have hp := Nat.mul_le_mul_right (l - 2) hk
  rw [Nat.mul_sub, Nat.mul_sub] at hp
  have h₁ := Nat.mul_le_mul_left k hl
  have h₂ := Nat.mul_le_mul_left 2 hl
  omega

theorem split_product_gt (hk : 2 < k) (hkl : k ≤ l) (hn : n = k + l) :
    2 * (n - 2) < k * l := by
  have hp := Nat.mul_le_mul_right (l - 2) hk
  rw [Nat.mul_sub, Nat.mul_sub, Nat.succ_mul, Nat.succ_mul] at hp
  have h₁ := Nat.mul_le_mul_left k (le_trans hk hkl)
  have h₂ := Nat.mul_le_mul_left 2 (le_trans hk hkl)
  omega

/-- After division by the number of shifts, the exceptional primary
contribution has exponent at most n²−2n+3. -/
theorem noncyclic_exponent_le (hk : 2 ≤ k) (hl : 2 ≤ l) (hn : n = k + l) :
    n^2 - k*l - 1 ≤ n^2 + 3 - 2*n := by
  have h := split_product_ge hk hl hn
  omega

/-- The diagonal saving l pays for the lattice loss τ=k(k−1)/2.
The endpoint cases k=l=2 and k=l=3 attain equality. -/
theorem cyclic_exponent_le (hk : 2 ≤ k) (hkl : k ≤ l) (hn : n = k + l) :
    n^2 - k*l - l + k*(k-1)/2 ≤ n^2 + 3 - 2*n := by
  have h₀ : k*k + 6 ≥ 5*k := by
    by_cases h : k = 2
    · subst k; decide
    have h₃ : 3 ≤ k := by omega
    nlinarith
  have h₁ : k*k + l ≤ k*l + k := by nlinarith
  have h₂ : k*l + l ≤ n^2 := by rw [hn]; nlinarith
  rw [Nat.mul_sub, Nat.mul_one]
  omega

end Matrices
