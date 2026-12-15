module

public import Matrices.EuclideanSection
public import Matrices.FrameIntBasis
public import Matrices.LatticeBasisChangeGL

@[expose] public section


namespace Matrices
open Submodule Module
noncomputable section

theorem euclideanIntegerLattice_span (n : ℕ) :
    span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ)) = euclideanIntegerLattice n := by
  let f := (euclideanCoordinates n).toLinearMap.restrictScalars ℤ
  have hf : Function.Injective f := (euclideanCoordinates n).injective
  have he : f ∘ (EuclideanSpace.basisFun (Fin n) ℝ) = Pi.basisFun ℝ (Fin n) := by
    funext i
    rw [Function.comp_apply, EuclideanSpace.basisFun_apply, Pi.basisFun_apply]
    rfl
  change _ = (span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))).comap f
  rw [← he, Set.range_comp, ← Submodule.map_span, Submodule.comap_map_eq_of_injective hf]

def euclideanIntegerBasis (n : ℕ) : Basis (Fin n) ℤ (euclideanIntegerLattice n) :=
  frameIntBasis (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.linearIndependent
    (euclideanIntegerLattice_span n)

@[simp] theorem euclideanIntegerBasis_apply (n : ℕ) (i : Fin n) :
    (euclideanIntegerBasis n i : EuclideanSpace ℝ (Fin n)) = EuclideanSpace.basisFun (Fin n) ℝ i :=
  frameIntBasis_apply _ _ _

variable {n : ℕ} (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))

def changedEuclideanBasis :
    Basis (Fin n) ℤ ((euclideanIntegerLattice n).map (e.toLinearMap.restrictScalars ℤ)) :=
  (euclideanIntegerBasis n).map ((e.toLinearEquiv.restrictScalars ℤ).submoduleMap _)

@[simp] theorem changedEuclideanBasis_apply (i : Fin n) :
    (changedEuclideanBasis e i : EuclideanSpace ℝ (Fin n)) =
      e (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  let eL : euclideanIntegerLattice n ≃ₗ[ℤ]
      ((euclideanIntegerLattice n).map (e.toLinearMap.restrictScalars ℤ)) :=
    (e.toLinearEquiv.restrictScalars ℤ).submoduleMap _
  rw [show changedEuclideanBasis e i = eL (euclideanIntegerBasis n i)
        from Basis.map_apply (euclideanIntegerBasis n) eL i, ← euclideanIntegerBasis_apply]
  rfl

theorem changed_euclidean_basis_gl
    (b : Basis (Fin n) ℤ ((euclideanIntegerLattice n).map (e.toLinearMap.restrictScalars ℤ))) :
    ∃ γ : Matrix.GeneralLinearGroup (Fin n) ℤ, ∀ j,
      (b j : EuclideanSpace ℝ (Fin n)) =
        ∑ i, γ i j • e (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  simpa only [euclideanIntegerBasis_apply] using!
    lattice_basis_change_gl (euclideanIntegerLattice n) e.toLinearEquiv (euclideanIntegerBasis n) b

end
end Matrices
