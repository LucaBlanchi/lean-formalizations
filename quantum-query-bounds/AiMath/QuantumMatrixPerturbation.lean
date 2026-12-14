module

public import Mathlib.Tactic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace AiMath.Quantum

open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Finite-vector version of the perturbation step in the parallel lower
bound. The nonnegative quadratic remainder is discarded, and the linear
remainder is bounded by Cauchy--Schwarz. -/
theorem nonnegative_diagonal_perturbation
    (b u : ι → ℝ) (c : ℝ) (hb : ∀ i, 0 ≤ b i) (hc : 0 ≤ c) :
    c^2 * (∑ i, b i) -
      2*c * Real.sqrt (∑ i, (b i)^2) * Real.sqrt (∑ i, (u i-c)^2) ≤
      ∑ i, b i * (u i)^2 := by
  have hpoint : ∀ i, c^2 * b i + 2*c*(b i*(u i-c)) ≤ b i*(u i)^2 := by
    intro i
    have h := mul_nonneg (hb i) (sq_nonneg (u i-c))
    nlinarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset ι)
    (fun i => -b i) (fun i => u i-c)
  simp only [neg_sq, neg_mul, Finset.sum_neg_distrib] at hcs
  have hmul := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2*c)
  nlinarith

/-- The diagonal-control estimate used before the perturbation argument.
It is a finite sum theorem about an actual matrix, rather than a bound on
an unspecified norm. -/
theorem diagonal_mass_square_le
    (K : Matrix ι κ ℝ) (C : Finset κ) (b : ι → ℝ) (σ : ℝ)
    (hb : ∀ i, 0 ≤ b i) (hbK : ∀ i, b i ≤ ∑ j ∈ C, K i j)
    (hcolumn : ∀ j ∈ C, (∑ i, (K i j)^2) ≤ σ) :
    (∑ i, (b i)^2) ≤ (C.card : ℝ)^2 * σ := by
  have hpoint : ∀ i, (b i)^2 ≤ (C.card : ℝ) * ∑ j ∈ C, (K i j)^2 := by
    intro i
    have hs : (b i)^2 ≤ (∑ j ∈ C, K i j)^2 := by
      apply pow_le_pow_left₀ (hb i) (hbK i)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq C (fun _ => (1 : ℝ)) (fun j => K i j)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    exact hs.trans hcs
  calc
    (∑ i, (b i)^2) ≤ ∑ i, (C.card : ℝ) * ∑ j ∈ C, (K i j)^2 :=
      Finset.sum_le_sum fun i _ => hpoint i
    _ = (C.card : ℝ) * ∑ j ∈ C, ∑ i, (K i j)^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (C.card : ℝ) * ∑ j ∈ C, σ := by
      apply mul_le_mul_of_nonneg_left
      · exact Finset.sum_le_sum hcolumn
      · positivity
    _ = (C.card : ℝ)^2 * σ := by simp [pow_two]; ring

#print axioms nonnegative_diagonal_perturbation
#print axioms diagonal_mass_square_le

end AiMath.Quantum
