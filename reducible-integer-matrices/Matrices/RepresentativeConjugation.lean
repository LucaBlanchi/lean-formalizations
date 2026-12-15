module

public import Matrices.IntegralGLDiscrete
public import Matrices.FrobEntry
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section


namespace Matrices
open Matrix

variable {n : ℕ}

theorem representative_conjugation (G U : GL (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ((G*U : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
      ((U⁻¹ : GL (Fin n) ℝ).val * A * U.val) *
      (((G*U : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)⁻¹) =
      G.val * A * G.val⁻¹ := by
  rw [Matrix.inv_eq_left_inv (Units.inv_mul (G*U)), Matrix.inv_eq_left_inv (Units.inv_mul G)]
  simp [← Matrix.mul_assoc]

theorem integer_representative_conjugation (G : GL (Fin n) ℝ) (γ : GL (Fin n) ℤ)
    (A : Matrix (Fin n) (Fin n) ℤ) :
    (G.val * (integralGLMap n γ).val) *
      (((γ⁻¹).val * A * γ.val).map (Int.castRingHom ℝ)) *
      (G.val * (integralGLMap n γ).val)⁻¹ = G.val * A.map (Int.castRingHom ℝ) * G.val⁻¹ := by
  have hm : (((γ⁻¹).val * A * γ.val).map (Int.castRingHom ℝ)) =
      ((integralGLMap n γ)⁻¹).val * A.map (Int.castRingHom ℝ) * (integralGLMap n γ).val := by
    have hγ := congrArg (fun u : GL (Fin n) ℝ => u.val) ((integralGLMap n).map_inv γ)
    change ((γ⁻¹).val.map (Int.castRingHom ℝ)) = ((integralGLMap n γ)⁻¹).val at hγ
    rw [Matrix.map_mul, Matrix.map_mul, hγ]
    rfl
  rw [hm]
  exact representative_conjugation G (integralGLMap n γ) (A.map (Int.castRingHom ℝ))
end Matrices
