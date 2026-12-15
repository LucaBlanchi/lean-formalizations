module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

@[expose] public section


namespace Matrices
open Matrix
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Conjugation keeps the matrix integral when the basis is unimodular. -/
def integralConjugation (g : GL ι R) : Matrix ι ι R ≃ₗ[R] Matrix ι ι R where
  toFun A := (g : Matrix ι ι R) * A * (↑g⁻¹ : Matrix ι ι R)
  invFun A := (↑g⁻¹ : Matrix ι ι R) * A * g
  left_inv A := by simp [← Matrix.mul_assoc]
  right_inv A := by simp [← Matrix.mul_assoc]
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp

theorem integralConjugation_charpoly (g : GL ι R) (A : Matrix ι ι R) :
    (integralConjugation g A).charpoly = A.charpoly :=
by
  change ((g : Matrix ι ι R) * A * (↑g⁻¹ : Matrix ι ι R)).charpoly = _
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
end Matrices
