module

public import Mathlib.Tactic
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.AlgebraMap

@[expose] public section

namespace AiMath.Quantum

open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Rectangular intertwining of powers, without any spectral hypothesis. -/
theorem rectangular_power_intertwine (A : Matrix ι κ ℝ) (B : Matrix κ ι ℝ) (k : ℕ) :
    (A * B)^k * A = A * (B * A)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    calc
      (A * B)^k * (A * B) * A = ((A * B)^k * A) * (B * A) := by simp only [Matrix.mul_assoc]
      _ = (A * (B * A)^k) * (B * A) := by rw [ih]
      _ = A * ((B * A)^k * (B * A)) := by rw [Matrix.mul_assoc]

/-- All positive-power traces of AB and BA agree, even when their sizes differ. -/
theorem rectangular_positive_power_trace
    (A : Matrix ι κ ℝ) (B : Matrix κ ι ℝ) (k : ℕ) :
    Matrix.trace ((A * B)^(k+1)) = Matrix.trace ((B * A)^(k+1)) := by
  calc
    Matrix.trace ((A * B)^(k+1)) = Matrix.trace (((A * B)^k * A) * B) := by
      rw [pow_succ, Matrix.mul_assoc]
    _ = Matrix.trace ((A * (B * A)^k) * B) := by rw [rectangular_power_intertwine]
    _ = Matrix.trace ((B * A) * (B * A)^k) := Matrix.trace_mul_cycle A ((B * A)^k) B
    _ = Matrix.trace ((B * A)^(k+1)) := by rw [← pow_succ']

/-- Polynomials vanishing at zero have equal trace on the two rectangular
products. The constant term condition is necessary when the dimensions differ. -/
theorem rectangular_polynomial_trace
    (A : Matrix ι κ ℝ) (B : Matrix κ ι ℝ) (p : Polynomial ℝ) (hp : p.eval 0 = 0) :
    Matrix.trace (Polynomial.aeval (A * B) p) =
      Matrix.trace (Polynomial.aeval (B * A) p) := by
  have hp0 : p.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hp
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range,
    Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.trace_smul, Matrix.trace_smul]
  cases k with
  | zero => simp [hp0]
  | succ k => rw [rectangular_positive_power_trace]

/-- For a finite Hermitian matrix, equality at its actual eigenvalues is
enough for equality of continuous-functional-calculus values. -/
theorem hermitian_cfc_eq_of_eigenvalues
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (f g : ℝ → ℝ)
    (hfg : ∀ i, f (hA.eigenvalues i) = g (hA.eigenvalues i)) :
    cfc f A = cfc g A := by
  rw [hA.cfc_eq, hA.cfc_eq]
  unfold Matrix.IsHermitian.cfc
  congr 1
  ext i j
  by_cases hij : i = j
  · subst j
    simp [hfg]
  · simp [Matrix.diagonal_apply_ne _ hij]

end AiMath.Quantum
