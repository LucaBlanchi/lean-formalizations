module

public import Mathlib.Basic.ENNReal.Basic
public import Matrices.FrobEntry
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section


namespace Matrices
open Matrix
open scoped ENNReal
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem conjugate_frob_left_orthogonal (h M : Matrix ι ι ℝ)
    {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) :
    frob ((U*h)*M*(U*h)⁻¹) = frob (h*M*h⁻¹) := by
  rw [Matrix.mul_inv_rev, Matrix.inv_eq_left_inv hU]
  convert frob_orthogonal_conj (h*M*h⁻¹) hU using 1;
    simp only [Matrix.mul_assoc]

theorem conjugate_indicator_left_orthogonal (h M : Matrix ι ι ℝ) (L : ℝ)
    {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) :
    {x : ℝ | x ≤ L}.indicator (fun _ => (1 : ℝ≥0∞)) (frob ((U*h)*M*(U*h)⁻¹)) =
    {x : ℝ | x ≤ L}.indicator (fun _ => (1 : ℝ≥0∞)) (frob (h*M*h⁻¹)) := by
  rw [conjugate_frob_left_orthogonal h M hU]
end Matrices
