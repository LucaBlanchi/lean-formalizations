module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators symmDiff

/-- The actual n-bit input space. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- The real sign of a Boolean coordinate. -/
def bitSign (b : Bool) : ℝ := if b then -1 else 1

/-- Walsh character, indexed by a subset of query coordinates. -/
def walsh {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℝ :=
  ∏ i, if i ∈ S then bitSign (x i) else 1

@[simp] theorem bitSign_sq (b : Bool) : bitSign b * bitSign b = 1 := by
  cases b <;> norm_num [bitSign]

@[simp] theorem walsh_empty {n : ℕ} (x : Cube n) : walsh ∅ x = 1 := by
  simp [walsh]

@[simp] theorem walsh_singleton {n : ℕ} (i : Fin n) (x : Cube n) :
    walsh {i} x = bitSign (x i) := by
  simp [walsh]

 theorem walsh_mul {n : ℕ} (S T : Finset (Fin n)) (x : Cube n) :
    walsh (S ∆ T) x = walsh S x * walsh T x := by
  simp only [walsh, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
    simp [Finset.mem_symmDiff, hs, ht]

@[simp] theorem walsh_sq {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    walsh S x * walsh S x = 1 := by
  rw [← walsh_mul]
  simp

/-- Orthogonality in counting measure, without any normalization convention. -/
theorem walsh_orthogonality {n : ℕ} (S T : Finset (Fin n)) :
    ∑ x : Cube n, walsh S x * walsh T x =
      if S = T then (2 : ℝ)^n else 0 := by
  classical
  by_cases h : S = T
  · subst T
    simp [Fintype.card_pi, Fintype.card_bool]
  · have hf : (∑ x : Cube n, walsh S x * walsh T x) =
        ∏ i : Fin n, ∑ b : Bool,
          (if i ∈ S then bitSign b else 1) * (if i ∈ T then bitSign b else 1) := by
      simp only [walsh, ← Finset.prod_mul_distrib]
      exact (Fintype.prod_sum (κ := fun _ : Fin n => Bool)
        (fun i b => (if i ∈ S then bitSign b else 1) *
          (if i ∈ T then bitSign b else 1))).symm
    rw [hf, if_neg h]
    obtain ⟨i, hi⟩ := Finset.symmDiff_nonempty.mpr h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rcases Finset.mem_symmDiff.mp hi with ⟨hs, ht⟩ | ⟨ht, hs⟩ <;>
      simp [hs, ht, Fintype.sum_bool, bitSign]

/-- Fourier coefficient with the normalized counting convention of the paper. -/
noncomputable def fourier {n : ℕ} (f : Cube n → ℝ) (S : Finset (Fin n)) : ℝ :=
  (2 : ℝ)^(- (n : ℤ)) * ∑ x, f x * walsh S x

/-- The exact character coefficient follows from counting-measure orthogonality. -/
theorem fourier_walsh {n : ℕ} (S T : Finset (Fin n)) :
    fourier (walsh S) T = if S = T then 1 else 0 := by
  rw [fourier, walsh_orthogonality]
  split_ifs with h
  · simp [zpow_neg, zpow_natCast]
  · simp

end AiMath.Quantum
