module

public import Matrices.QRMeasurable
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section


/-! Equivariance of Gram–Schmidt, including at linear dependencies. -/
namespace Matrices
open InnerProductSpace Submodule Finset Matrix
open scoped RealInnerProductSpace
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n m : ℕ}

theorem gramSchmidt_isometry (e : E →ₗᵢ[ℝ] F) (v : Fin n → E) (j : Fin n) :
    gramSchmidt ℝ (e ∘ v) j = e (gramSchmidt ℝ v j) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [gramSchmidt_def ℝ _ j, gramSchmidt_def ℝ v j, map_sub, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Function.comp_apply, starProjection_singleton, ih i (mem_Iio.mp hi),
      e.inner_map_map, e.norm_map, map_smul]

theorem qrQ_isometry (e : E →ₗᵢ[ℝ] F) (v : Fin n → E) :
    qrQ (e ∘ v) = e ∘ qrQ v := by
  funext j
  simp [qrQ, gramSchmidtNormed, gramSchmidt_isometry]

theorem qrR_isometry (e : E →ₗᵢ[ℝ] F) (v : Fin n → E) :
    qrR (e ∘ v) = qrR v := by
  ext i j
  simp [qrR, qrQ_isometry]

theorem qrQ_isometryEquiv (e : E ≃ₗᵢ[ℝ] F) (v : Fin n → E) :
    qrQ (e ∘ v) = e ∘ qrQ v := qrQ_isometry e.toLinearIsometry v

theorem qrR_isometryEquiv (e : E ≃ₗᵢ[ℝ] F) (v : Fin n → E) :
    qrR (e ∘ v) = qrR v := qrR_isometry e.toLinearIsometry v

theorem qrR_left_orthogonal (A : Matrix (Fin m) (Fin n) ℝ)
    {U : Matrix (Fin m) (Fin m) ℝ} (hU : Uᵀ * U = 1) :
    qrR (fun j => WithLp.toLp 2 ((U * A).col j)) =
      qrR (fun j => WithLp.toLp 2 (A.col j)) := by
  have he : ∀ x y, ⟪U.toEuclideanLin x, U.toEuclideanLin y⟫ = ⟪x, y⟫ := by
    intro x y
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change (U *ᵥ y.ofLp) ⬝ᵥ (U *ᵥ x.ofLp) = y.ofLp ⬝ᵥ x.ofLp
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hU, one_mulVec]
  exact qrR_isometry (U.toEuclideanLin.isometryOfInner he) (fun j => WithLp.toLp 2 (A.col j))

end
end Matrices
