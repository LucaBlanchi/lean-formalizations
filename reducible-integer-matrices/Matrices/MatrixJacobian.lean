module

public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Basic.Real.Basic

@[expose] public section


/-! The Jacobian of left and right multiplication on rectangular matrices (§2). -/
namespace Matrices

open Matrix
open scoped Kronecker

variable {ι κ : Type*}

def matrix_vec_equiv : Matrix ι κ ℝ ≃ₗ[ℝ] (κ × ι → ℝ) where
  toFun := Matrix.vec
  invFun v := Matrix.of fun i j => v (j, i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype ι] [Fintype κ] (R : Matrix ι ι ℝ) (S : Matrix κ κ ℝ)

noncomputable def matrix_transport : Module.End ℝ (Matrix ι κ ℝ) where
  toFun X := R * X * S
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

@[simp] theorem matrix_transport_apply (X : Matrix ι κ ℝ) :
    matrix_transport R S X = R * X * S := rfl

variable [DecidableEq ι] [DecidableEq κ]

theorem matrix_transport_det :
    LinearMap.det (matrix_transport R S) = R.det ^ Fintype.card κ * S.det ^ Fintype.card ι := by
  let e : Matrix ι κ ℝ ≃ₗ[ℝ] (κ × ι → ℝ) := matrix_vec_equiv
  have he : e.toLinearMap ∘ₗ matrix_transport R S ∘ₗ e.symm.toLinearMap =
      Matrix.toLin' (Sᵀ ⊗ₖ R) := by
    apply LinearMap.ext
    intro v
    obtain ⟨X, rfl⟩ := e.surjective v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      matrix_transport_apply, Matrix.toLin'_apply]
    change Matrix.vec (R * X * S) = (Sᵀ ⊗ₖ R) *ᵥ Matrix.vec X
    rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose]
  rw [← LinearMap.det_conj (matrix_transport R S) e, he, LinearMap.det_toLin',
    Matrix.det_kronecker, Matrix.det_transpose, mul_comm]

theorem matrix_transport_abs_det :
    |LinearMap.det (matrix_transport R S)| =
      |R.det| ^ Fintype.card κ * |S.det| ^ Fintype.card ι := by
  rw [matrix_transport_det, abs_mul, abs_pow, abs_pow]

end Matrices
