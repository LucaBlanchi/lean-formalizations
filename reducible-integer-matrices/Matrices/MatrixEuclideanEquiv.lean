module

public import Matrices.EuclideanIntegerBasis
public import Matrices.AveragingDetBound

@[expose] public section


namespace Matrices
open Matrix Module
noncomputable section

variable {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}

def matrixEuclideanEquiv (hu : IsUnit G) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    { G.toEuclideanLin with
      invFun := (G⁻¹).toEuclideanLin
      left_inv := by
        intro x
        apply (euclideanCoordinates n).injective
        change G⁻¹ *ᵥ G *ᵥ (euclideanCoordinates n x) = _
        rw [mulVec_mulVec, nonsing_inv_mul _ (G.isUnit_iff_isUnit_det.mp hu), one_mulVec]
      right_inv := by
        intro x
        apply (euclideanCoordinates n).injective
        change G *ᵥ G⁻¹ *ᵥ (euclideanCoordinates n x) = _
        rw [mulVec_mulVec, mul_nonsing_inv _ (G.isUnit_iff_isUnit_det.mp hu), one_mulVec] }

@[simp] theorem matrixEuclideanEquiv_apply (hu : IsUnit G) (x : EuclideanSpace ℝ (Fin n)) :
    matrixEuclideanEquiv hu x = G.toEuclideanLin x := rfl

@[simp] theorem matrixEuclideanEquiv_symm_apply (hu : IsUnit G) (x : EuclideanSpace ℝ (Fin n)) :
    (matrixEuclideanEquiv hu).symm x = (G⁻¹).toEuclideanLin x := rfl

theorem matrixEuclideanEquiv_column (hu : IsUnit G) (i : Fin n) :
    euclideanCoordinates n (matrixEuclideanEquiv hu (EuclideanSpace.basisFun (Fin n) ℝ i)) =
      G.col i := by
  rw [EuclideanSpace.basisFun_apply]
  exact mulVec_single_one G i

open scoped Matrix.Norms.Elementwise in
theorem matrixEuclideanEquiv_norms (hu : IsUnit G) (h : ‖G‖ < 2) (hi : ‖G⁻¹‖ < 2) :
    ‖(matrixEuclideanEquiv hu).toContinuousLinearMap‖ ≤ 2 * n ∧
    ‖(matrixEuclideanEquiv hu).symm.toContinuousLinearMap‖ ≤ 2 * n :=
  ⟨entry_operator_bound_two h, entry_operator_bound_two hi⟩

theorem matrix_euclidean_basis_gl (hu : IsUnit G)
    (b : Basis (Fin n) ℤ ((euclideanIntegerLattice n).map
      ((matrixEuclideanEquiv hu).toLinearMap.restrictScalars ℤ))) :
    ∃ γ : GL (Fin n) ℤ, ∀ i j, (b j : EuclideanSpace ℝ (Fin n)) i =
      (G * (integralGLMap n γ).val) i j := by
  obtain ⟨γ,hγ⟩ := changed_euclidean_basis_gl (matrixEuclideanEquiv hu) b
  refine ⟨γ, fun i j => ?_⟩
  have he := congrArg (euclideanCoordinates n) (hγ j)
  simp only [map_sum, map_zsmul, matrixEuclideanEquiv_column] at he
  change euclideanCoordinates n (b j : EuclideanSpace ℝ (Fin n)) i = _
  rw [he, Finset.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  change γ a j • G i a = G i a * (γ a j : ℝ)
  rw [zsmul_eq_mul, mul_comm]

end
end Matrices
