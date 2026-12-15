module

public import Matrices.ProjectionSpacing

@[expose] public section


namespace Matrices
open Submodule Module
noncomputable section

variable {n : ℕ} {v : Fin n → ℤ}

theorem mem_euclideanIntegerLattice_iff_vector {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ euclideanIntegerLattice n ↔ ∃ z,euclideanIntVector z=x := by
  constructor
  · intro hx
    obtain ⟨z,hz⟩ := mem_realIntegerLattice.mp (show euclideanCoordinates n x ∈ realIntegerLattice n from hx)
    refine ⟨z,(euclideanCoordinates n).injective ?_⟩
    rw [euclideanIntVector,ContinuousLinearEquiv.apply_symm_apply,hz]
  · rintro ⟨z,rfl⟩
    change euclideanCoordinates n (euclideanIntVector z) ∈ realIntegerLattice n
    rw [euclideanIntVector,ContinuousLinearEquiv.apply_symm_apply]
    exact mem_realIntegerLattice.mpr ⟨z,rfl⟩

theorem PrimitiveVector.projected_hyperplane_lattice (h : PrimitiveVector v) :
    projectedLattice (integerHyperplane v) =
      span ℤ ({hyperplaneSpacing h} : Set ((euclideanSpan (integerHyperplane v))ᗮ)) := by
  have hb : hyperplaneSpacing h ∈ projectedLattice (integerHyperplane v) := by
    have hcopy := h
    obtain ⟨w,hw⟩ := hcopy
    have hw' : ∑ i,v i*w i=1 := by simpa only [mul_comm] using hw
    refine ⟨euclideanIntVector w,mem_euclideanIntegerLattice_iff_vector.mpr ⟨w,rfl⟩,?_⟩
    change (euclideanSpan (integerHyperplane v))ᗮ.orthogonalProjectionOnto (euclideanIntVector w) = _
    rw [PrimitiveVector.projection_spacing h,hw',one_smul]
  apply le_antisymm
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := hx
    obtain ⟨z,rfl⟩ := mem_euclideanIntegerLattice_iff_vector.mp hy
    change (euclideanSpan (integerHyperplane v))ᗮ.orthogonalProjectionOnto (euclideanIntVector z) ∈ _
    rw [PrimitiveVector.projection_spacing h]
    exact mem_span_singleton.mpr ⟨_,rfl⟩
  · exact span_le.mpr (Set.singleton_subset_iff.mpr hb)

theorem PrimitiveVector.spacing_norm (h : PrimitiveVector v) :
    ‖hyperplaneSpacing h‖=‖euclideanIntVector v‖⁻¹ := by
  have hv : euclideanIntVector v ≠ 0 := fun he => h.normal_ne_zero (Subtype.ext he)
  have hn := norm_ne_zero_iff.mpr hv
  rw [hyperplaneSpacing,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  change (‖euclideanIntVector v‖^2)⁻¹*‖euclideanIntVector v‖=‖euclideanIntVector v‖⁻¹
  field_simp

theorem PrimitiveVector.hyperplane_height (h : PrimitiveVector v) :
    rationalHeight (integerHyperplane v)=‖euclideanIntVector v‖ := by
  have hv : euclideanIntVector v ≠ 0 := fun he => h.normal_ne_zero (Subtype.ext he)
  have hd : finrank ℝ ((euclideanSpan (integerHyperplane v))ᗮ)=1 := by
    rw [h.real_hyperplane,orthogonal_orthogonal,finrank_span_singleton hv]
  have hb : hyperplaneSpacing h ≠ 0 := by
    intro he
    have hs := h.spacing_norm
    rw [he,norm_zero] at hs
    exact (inv_ne_zero (norm_ne_zero_iff.mpr hv)) hs.symm
  have hp := projectedLattice_covolume (integerHyperplane v)
  rw [h.projected_hyperplane_lattice,line_covolume _ hb hd,h.spacing_norm] at hp
  have he := congrArg (fun x : ℝ => x⁻¹) hp
  simpa only [inv_inv] using he.symm

end
end Matrices
