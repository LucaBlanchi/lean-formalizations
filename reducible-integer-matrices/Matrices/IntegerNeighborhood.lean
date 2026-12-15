module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section


namespace Matrices

theorem int_eq_of_near {a b : ℤ} (h : |(a : ℝ) - b| < 1) : a = b := by
  have hh : |((a-b : ℤ) : ℝ)| < 1 := by simpa using h
  have h₁ : (-1:ℤ) < a-b := by exact_mod_cast (abs_lt.mp hh).1
  have h₂ : a-b < (1:ℤ) := by exact_mod_cast (abs_lt.mp hh).2
  omega

theorem integral_identity_isolated {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i j, |(A i j : ℝ) - ((1 : Matrix (Fin n) (Fin n) ℤ) i j : ℝ)| < 1) :
    A = 1 := by
  ext i j
  exact int_eq_of_near (h i j)

theorem integral_box_injective {ι κ : Type*} (A B : Matrix ι κ ℤ)
    (h : ∀ i j, |(A i j : ℝ) - B i j| < 1) : A = B := by
  ext i j
  exact int_eq_of_near (h i j)
end Matrices
