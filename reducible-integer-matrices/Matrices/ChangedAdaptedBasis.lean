module

public import Matrices.AdaptedLatticeBasis
public import Matrices.AdaptedReducedPair

@[expose] public section


namespace Matrices
open Submodule Module

theorem exists_changed_adapted_basis {n k l : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (W : Submodule ℚ (Fin n → ℚ)) (hk : finrank ℚ W = k) (hl : n-k = l) :
    Nonempty (AdaptedLatticeBasis
      ((euclideanIntegerLattice n).map (e.toLinearMap.restrictScalars ℤ))
      ((euclideanSpan W).map e.toLinearMap) k l) := by
  let Γ := (euclideanIntegerLattice n).map (e.toLinearMap.restrictScalars ℤ)
  let P := (euclideanSpan W).map e.toLinearMap
  have hs : Γ.comap (P.subtype.restrictScalars ℤ) = changedSection e W :=
    (changedSection_eq e W).symm
  have hq : Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ) =
      changedProjectedLattice e W := rfl
  have : DiscreteTopology (Γ.comap (P.subtype.restrictScalars ℤ)) :=
    hs.symm ▸ (inferInstance : DiscreteTopology (changedSection e W))
  have : DiscreteTopology (Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)) :=
    hq.symm ▸ (inferInstance : DiscreteTopology (changedProjectedLattice e W))
  apply exists_adapted_lattice_basis Γ P
  · rw [hs]; exact changedSection_span e W
  · rw [hq]; exact changedProjectedLattice_span e W
  · exact (changedSection_finrank e W).trans hk
  · exact (changedProjected_finrank e W).trans (by rw [hk]; exact hl)
end Matrices
