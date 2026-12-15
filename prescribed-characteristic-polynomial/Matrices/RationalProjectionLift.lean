module

public import Matrices.ProjectionLift

@[expose] public section


namespace Matrices
open Submodule Module
noncomputable section

variable {n : ℕ}

def euclideanRat (n : ℕ) :=
  ((euclideanCoordinates n).symm.toLinearMap.restrictScalars ℚ).comp (rationalToReal n)

def rationalCore (U : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :=
  (U.restrictScalars ℚ).comap (euclideanRat n)

theorem euclideanRat_mem_iff (W : Submodule ℚ (Fin n → ℚ)) (x : Fin n → ℚ) :
    euclideanRat n x ∈ euclideanSpan W ↔ x ∈ W := by
  change euclideanCoordinates n ((euclideanCoordinates n).symm (rationalToReal n x)) ∈ realSpan W ↔ _
  rw [ContinuousLinearEquiv.apply_symm_apply, rationalToReal_mem_realSpan]

theorem euclideanSpan_mono {W V : Submodule ℚ (Fin n → ℚ)} (h : W ≤ V) :
    euclideanSpan W ≤ euclideanSpan V := by
  apply Submodule.comap_mono
  apply span_mono
  rintro _ ⟨x,rfl⟩
  exact ⟨⟨x.val,h x.property⟩,rfl⟩

theorem euclideanSpan_rationalCore_le (U : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    euclideanSpan (rationalCore U) ≤ U := by
  intro x hx
  have he : realSpan (rationalCore U) ≤ U.comap (euclideanCoordinates n).symm.toLinearMap := by
    apply span_le.mpr
    rintro _ ⟨z,rfl⟩
    exact z.property
  have hm : (euclideanCoordinates n).symm (euclideanCoordinates n x) ∈ U := he hx
  simpa using hm

theorem integral_mem_euclideanSpan_core {U : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ euclideanIntegerLattice n) (hu : x ∈ U) :
    x ∈ euclideanSpan (rationalCore U) := by
  obtain ⟨z,hz⟩ := mem_realIntegerLattice.mp
    (show euclideanCoordinates n x ∈ realIntegerLattice n from hx)
  have he : euclideanRat n (castRatVec (Fin n) z) = x := by
    change (euclideanCoordinates n).symm (castRealVec n z) = x
    rw [hz, ContinuousLinearEquiv.symm_apply_apply]
  rw [← he, euclideanRat_mem_iff]
  change euclideanRat n (castRatVec (Fin n) z) ∈ U
  rwa [he]

variable (W : Submodule ℚ (Fin n → ℚ)) (G : Submodule ℝ (euclideanSpan W)ᗮ)

def rationalProjectionLift := rationalCore (projectionLift (euclideanSpan W) G)

theorem le_rationalProjectionLift : W ≤ rationalProjectionLift W G := by
  intro x hx
  exact le_projectionLift (euclideanSpan W) G ((euclideanRat_mem_iff W x).mpr hx)

theorem euclideanSpan_rationalProjectionLift
    (hG : span ℝ (((projectedLattice W).comap (G.subtype.restrictScalars ℤ)) : Set G) = ⊤) :
    euclideanSpan (rationalProjectionLift W G) = projectionLift (euclideanSpan W) G := by
  let U := projectionLift (euclideanSpan W) G
  let V := euclideanSpan (rationalProjectionLift W G)
  let p := (euclideanSpan W)ᗮ.orthogonalProjectionOnto.toLinearMap
  have hV : euclideanSpan W ≤ V := euclideanSpan_mono (le_rationalProjectionLift W G)
  have hg : G ≤ V.map p := by
    have h : ⊤ ≤ (V.map p).comap G.subtype := by
      rw [← hG]
      apply span_le.mpr
      intro y hy
      obtain ⟨x,hx,hxy⟩ := (show y.val ∈ projectedLattice W from hy)
      change p x = y.val at hxy
      have hu : x ∈ U := show p x ∈ G by rw [hxy]; exact y.property
      exact ⟨x,integral_mem_euclideanSpan_core hx hu,hxy⟩
    exact fun y hy => h (show (⟨y,hy⟩ : G) ∈ ⊤ by trivial)
  refine le_antisymm (euclideanSpan_rationalCore_le _) ?_
  intro x hx
  obtain ⟨y,hy,he⟩ := hg (show p x ∈ G from hx)
  have hm : x-y ∈ euclideanSpan W := by
    have hp : (euclideanSpan W)ᗮ.orthogonalProjectionOnto (x-y) = 0 := by
      change p (x-y) = 0
      rw [map_sub, he, sub_self]
    simpa using (euclideanSpan W)ᗮ.orthogonalProjectionOnto_eq_zero_iff.mp hp
  exact (sub_add_cancel x y) ▸ V.add_mem (hV hm) hy

end
end Matrices
