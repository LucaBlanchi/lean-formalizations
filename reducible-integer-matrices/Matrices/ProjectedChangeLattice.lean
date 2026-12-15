module

public import Matrices.QuotientChange
public import Matrices.LatticeChange
public import Matrices.ProjectedHeight

@[expose] public section


namespace Matrices
open Submodule

/-- Changing coordinates before projecting gives the induced change on the quotient lattice. -/
theorem projected_change_lattice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (e : E ≃L[ℝ] E) (P : Submodule ℝ E) (Γ : Submodule ℤ E) :
    (Γ.map (e.toLinearMap.restrictScalars ℤ)).map
      ((P.map e.toLinearMap)ᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ) =
    (Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)).map
      ((quotientChange e P).toLinearMap.restrictScalars ℤ) := by
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro x
  exact (quotientChange_projection e P x).symm

variable {n : ℕ} (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (W : Submodule ℚ (Fin n → ℚ))

noncomputable def changedProjectedLattice :
    Submodule ℤ ((euclideanSpan W).map e.toLinearMap)ᗮ :=
  ((euclideanIntegerLattice n).map (e.toLinearMap.restrictScalars ℤ)).map
    (((euclideanSpan W).map e.toLinearMap)ᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)

theorem changedProjectedLattice_eq :
    changedProjectedLattice e W =
      (projectedLattice W).map ((quotientChange e (euclideanSpan W)).toLinearMap.restrictScalars ℤ) :=
  projected_change_lattice e (euclideanSpan W) (euclideanIntegerLattice n)

instance changedProjectedLattice_discrete : DiscreteTopology (changedProjectedLattice e W) := by
  rw [changedProjectedLattice_eq]
  exact lattice_change_discrete _ _

theorem changedProjectedLattice_span :
    span ℝ (changedProjectedLattice e W : Set ((euclideanSpan W).map e.toLinearMap)ᗮ) = ⊤ := by
  rw [changedProjectedLattice_eq]
  exact lattice_change_full _ (projectedLattice_span W) _

instance changedProjectedLattice_isZLattice : IsZLattice ℝ (changedProjectedLattice e W) :=
  ⟨changedProjectedLattice_span e W⟩

end Matrices
