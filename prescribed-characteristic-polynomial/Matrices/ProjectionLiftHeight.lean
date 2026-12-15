module

public import Matrices.RationalProjectionLift

@[expose] public section


namespace Matrices
open Submodule Module MeasureTheory ZLattice

variable {n : ℕ} (W : Submodule ℚ (Fin n → ℚ)) (G : Submodule ℝ (euclideanSpan W)ᗮ)
    (hG : span ℝ (((projectedLattice W).comap (G.subtype.restrictScalars ℤ)) : Set G) = ⊤)

include hG

theorem rationalProjectionLift_finrank :
    finrank ℚ (rationalProjectionLift W G) = finrank ℚ W + finrank ℝ G := by
  rw [← euclideanSpan_finrank, euclideanSpan_rationalProjectionLift W G hG,
    projectionLift_finrank, euclideanSpan_finrank]

theorem projectedLattice_lift_covolume :
    covolume (projectedLattice (rationalProjectionLift W G)) =
      covolume ((projectedLattice W).map (Gᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)) := by
  let e := projectionLiftOrth (euclideanSpan W) G
  let L := (projectedLattice W).map (Gᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)
  have := section_discrete (projectedLattice W) G
  have hd : DiscreteTopology L := projection_discrete _ _ hG
  have hl : IsZLattice ℝ L := ⟨projection_full _ _ (projectedLattice_span W)⟩
  have he : (euclideanIntegerLattice n).map
      ((projectionLift (euclideanSpan W) G)ᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ) =
      ZLattice.comap ℝ L e.symm.toContinuousLinearEquiv.toLinearMap := by
    ext x
    change (∃ z ∈ euclideanIntegerLattice n,
      (projectionLift (euclideanSpan W) G)ᗮ.orthogonalProjectionOnto z = x) ↔
      ∃ y ∈ projectedLattice W, Gᗮ.orthogonalProjectionOnto y = e.symm x
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨(euclideanSpan W)ᗮ.orthogonalProjectionOnto z,⟨z,hz,rfl⟩,?_⟩
      rw [← projectionLift_orthogonalProjection, show e = projectionLiftOrth _ _ from rfl,
        LinearIsometryEquiv.symm_apply_apply]
    · rintro ⟨y,⟨z,hz,rfl⟩,hy⟩
      refine ⟨z,hz,?_⟩
      rw [← projectionLift_orthogonalProjection]
      exact (congrArg e hy).trans (e.apply_symm_apply x)
  let mass := fun U : Submodule ℝ (EuclideanSpace ℝ (Fin n)) =>
    covolume ((euclideanIntegerLattice n).map
      (Uᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ))
  refine (congrArg mass (euclideanSpan_rationalProjectionLift W G hG)).trans ?_
  unfold mass
  rw [he]
  exact covolume_comap L volume volume (e := e.symm.toContinuousLinearEquiv) e.symm.measurePreserving

theorem rationalProjectionLift_height :
    rationalHeight (rationalProjectionLift W G) =
      rationalHeight W * covolume ((projectedLattice W).comap (G.subtype.restrictScalars ℤ)) := by
  have := section_discrete (projectedLattice W) G
  have : IsZLattice ℝ ((projectedLattice W).comap (G.subtype.restrictScalars ℤ)) := ⟨hG⟩
  have := projection_discrete (projectedLattice W) G hG
  have : IsZLattice ℝ ((projectedLattice W).map
      (Gᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)) :=
    ⟨projection_full _ _ (projectedLattice_span W)⟩
  have h := covolume_section_mul_projected (projectedLattice W) G
  rw [← projectedLattice_lift_covolume W G hG, projectedLattice_covolume,
    projectedLattice_covolume, ← div_eq_mul_inv, ← one_div (rationalHeight W)] at h
  have hu := (div_eq_div_iff (rationalHeight_pos _).ne' (rationalHeight_pos _).ne').mp h
  rw [one_mul, mul_comm] at hu
  exact hu.symm

end Matrices
