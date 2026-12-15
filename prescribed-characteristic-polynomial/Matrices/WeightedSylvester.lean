module

public import Matrices.MatrixJacobian
public import Matrices.FrobEntry
public import Matrices.Sylvester
public import Matrices.ProjectionFull
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section


namespace Matrices
open Matrix Submodule
noncomputable section

open scoped Matrix.Norms.Frobenius in
theorem frob_eq_norm {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    frob A = ‖A‖ := by
  simp [frob, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow, Real.norm_eq_abs]

theorem frob_mul_le {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    (A : Matrix ι κ ℝ) (B : Matrix κ τ ℝ) : frob (A * B) ≤ frob A * frob B := by
  rw [frob_eq_norm, frob_eq_norm, frob_eq_norm]
  exact Matrix.frobenius_norm_mul A B

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {R : Matrix ι ι ℝ} {S : Matrix κ κ ℝ}

def weightedMatrixEquiv (hR : IsUnit R.det) (hS : IsUnit S.det) :
    Matrix ι κ ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (κ × ι) :=
  let e : Matrix ι κ ℝ ≃ₗ[ℝ] Matrix ι κ ℝ :=
    { matrix_transport R S with
      invFun := matrix_transport R⁻¹ S⁻¹
      left_inv := by
        intro X
        change R⁻¹ * (R * X * S) * S⁻¹ = X
        rw [← Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hR,
          Matrix.mul_assoc, mul_nonsing_inv _ hS, Matrix.mul_one]
      right_inv := by
        intro X
        change R * (R⁻¹ * X * S⁻¹) * S = X
        rw [← Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hR,
          Matrix.mul_assoc, nonsing_inv_mul _ hS, Matrix.mul_one] }
  e.trans (matrix_vec_equiv.trans ((PiLp.continuousLinearEquiv 2 ℝ (fun _ => ℝ)).toLinearEquiv).symm)

theorem weightedMatrixEquiv_norm (hR : IsUnit R.det) (hS : IsUnit S.det)
    (X : Matrix ι κ ℝ) : ‖weightedMatrixEquiv hR hS X‖ = frob (R * X * S) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (frob_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, frob_sq, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : Matrix ι κ ℝ ≃ₗ[ℝ] E) (B : Matrix ι ι ℝ) (C : Matrix κ κ ℝ)

def sylvesterImage : Submodule ℝ E :=
  (LinearMap.range (sylvester B C)).map e.toLinearMap

def sylvesterProjection : Matrix ι κ ℝ →ₗ[ℝ] (sylvesterImage e B C)ᗮ :=
  (sylvesterImage e B C)ᗮ.orthogonalProjectionOnto.toLinearMap.comp e.toLinearMap

omit [DecidableEq ι] [DecidableEq κ] in
theorem sylvesterProjection_zero_iff (Y : Matrix ι κ ℝ) :
    sylvesterProjection e B C Y = 0 ↔ Y ∈ LinearMap.range (sylvester B C) := by
  change (sylvesterImage e B C)ᗮ.orthogonalProjectionOnto (e Y) = 0 ↔ _
  rw [orthogonalProjectionOnto_eq_zero_iff, orthogonal_orthogonal]
  exact ⟨fun ⟨X,hX,h⟩ => e.injective h ▸ hX, fun h => ⟨_,h,rfl⟩⟩

omit [DecidableEq ι] [DecidableEq κ] in
theorem sylvesterProjection_mul_le {L : ℝ} (h : ∀ X, ‖e (B * X)‖ ≤ L * ‖e X‖)
    (Y : Matrix ι κ ℝ) :
    ‖sylvesterProjection e B C (B * Y)‖ ≤ L * ‖sylvesterProjection e B C Y‖ := by
  let P := sylvesterImage e B C
  let W := e.symm (sylvesterProjection e B C Y : E)
  have he : e W = (sylvesterProjection e B C Y : E) := e.apply_symm_apply _
  have hw : sylvesterProjection e B C W = sylvesterProjection e B C Y := by
    change Pᗮ.orthogonalProjectionOnto (e W) = _
    rw [he, Pᗮ.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hz : Y - W ∈ LinearMap.range (sylvester B C) := by
    rw [← sylvesterProjection_zero_iff e, map_sub, hw, sub_self]
  have hbw : sylvesterProjection e B C (B * Y) = sylvesterProjection e B C (B * W) := by
    rw [← sub_eq_zero, ← map_sub, ← Matrix.mul_sub, sylvesterProjection_zero_iff]
    obtain ⟨X,hX⟩ := hz
    refine ⟨B * X, ?_⟩
    rw [← hX]
    change B * X * C - B * (B * X) = B * (X * C - B * X)
    rw [Matrix.mul_sub, Matrix.mul_assoc]
  rw [hbw]
  exact (Pᗮ.norm_orthogonalProjectionOnto_apply_le (e (B * W))).trans
    ((h W).trans_eq (by rw [he]; rfl))

variable {B C}

theorem weighted_sylvester_bound (hR : IsUnit R.det) (hS : IsUnit S.det)
    (C : Matrix κ κ ℝ) {L : ℝ} (h : frob (R * B * R⁻¹) ≤ L)
    (Y : Matrix ι κ ℝ) :
    ‖sylvesterProjection (weightedMatrixEquiv hR hS) B C (B * Y)‖ ≤
      L * ‖sylvesterProjection (weightedMatrixEquiv hR hS) B C Y‖ := by
  apply sylvesterProjection_mul_le
  intro X
  rw [weightedMatrixEquiv_norm, weightedMatrixEquiv_norm]
  have he : R * (B * X) * S = R * B * R⁻¹ * (R * X * S) := by
    rw [Matrix.mul_assoc (R * B) R⁻¹, ← Matrix.mul_assoc R⁻¹, nonsing_inv_mul_cancel_left _ _ hR,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [he]
  exact (frob_mul_le _ _).trans (mul_le_mul_of_nonneg_right h (frob_nonneg _))

theorem weighted_sylvester_orbit_bound (hR : IsUnit R.det) (hS : IsUnit S.det)
    (C : Matrix κ κ ℝ) {L : ℝ} (h : frob (R * B * R⁻¹) ≤ L)
    {Y : Matrix ι κ ℝ} (hy : ‖sylvesterProjection (weightedMatrixEquiv hR hS) B C Y‖ ≤ L)
    (i : ℕ) :
    ‖sylvesterProjection (weightedMatrixEquiv hR hS) B C (B ^ i * Y)‖ ≤ L ^ (i+1) := by
  induction i with
  | zero => simpa using hy
  | succ i ih =>
    rw [pow_succ' B, Matrix.mul_assoc, pow_succ' L (i+1)]
    exact (weighted_sylvester_bound hR hS C h _).trans
      (mul_le_mul_of_nonneg_left ih ((frob_nonneg _).trans h))

end
end Matrices
