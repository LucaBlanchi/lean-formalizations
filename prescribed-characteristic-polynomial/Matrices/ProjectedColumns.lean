module

public import Matrices.RationalHeightBound
public import Matrices.ProjectedHeight
public import Matrices.EntryOperatorBound
public import Matrices.SectionInvariant

@[expose] public section


namespace Matrices
open Matrix Module Submodule
noncomputable section
variable {n k : ℕ} (C : Matrix (Fin n) (Fin n) ℤ)

abbrev kernelQ := LinearMap.ker (C.map (Int.castRingHom ℚ)).toLin'
abbrev imageQ := LinearMap.range (C.map (Int.castRingHom ℚ)).toLin'

def projectedQ : (Fin n → ℚ) →ₗ[ℚ] (euclideanSpan (kernelQ C))ᗮ :=
  (((euclideanSpan (kernelQ C))ᗮ.orthogonalProjectionOnto.toLinearMap.comp
    (euclideanCoordinates n).symm.toLinearMap).restrictScalars ℚ).comp (rationalToReal n)

theorem projectedQ_kernel {x : Fin n → ℚ} (hx : x ∈ kernelQ C) :
    projectedQ C x = 0 := by
  change (euclideanSpan (kernelQ C))ᗮ.orthogonalProjectionOnto ((euclideanCoordinates n).symm (rationalToReal n x)) = 0
  apply orthogonalProjectionOnto_orthogonal_apply_eq_zero
  change euclideanCoordinates n ((euclideanCoordinates n).symm (rationalToReal n x)) ∈
    realSpan (kernelQ C)
  rwa [ContinuousLinearEquiv.apply_symm_apply,rationalToReal_mem_realSpan]

theorem projected_columns_independent {z : Fin k → Fin n → ℤ}
    (hv : LinearIndependent ℝ (fun i => projectedQ C (castRatVec _ (z i)))) :
    LinearIndependent ℚ (castRatVec (Fin n) ∘ fun i => C *ᵥ z i) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have hh : ∑ i, a i • castRatVec (Fin n) (z i) ∈ kernelQ C := by
    rw [LinearMap.mem_ker, map_sum]
    simp only [map_smul, Matrix.toLin'_apply]
    simpa only [Function.comp_apply, castRatVec_mulVec] using ha
  have he := projectedQ_kernel C hh
  rw [map_sum] at he
  simp only [map_smul] at he
  exact Rat.cast_injective (α := ℝ) (by
    rw [Rat.cast_zero]
    exact Fintype.linearIndependent_iff.mp hv (fun i => (a i : ℝ)) he i)

theorem matrix_kills_realSpan :
    euclideanSpan (kernelQ C) ≤ LinearMap.ker (C.map (Int.castRingHom ℝ)).toEuclideanLin := by
  let L := (C.map (Int.castRingHom ℝ)).toEuclideanLin
  have he : realSpan (kernelQ C) ≤ (LinearMap.ker L).comap (euclideanCoordinates n).symm.toLinearMap := by
    apply span_le.mpr
    rintro _ ⟨x,rfl⟩
    change L ((euclideanCoordinates n).symm (rationalToReal n x.val)) = 0
    have hx := LinearMap.mem_ker.mp x.property
    ext i
    change (∑ j, (C i j : ℝ) * (x.val j : ℝ)) = 0
    have hh := congrArg (fun y : Fin n → ℚ => (y i : ℝ)) hx
    change ((∑ j, (C i j : ℚ) * x.val j : ℚ) : ℝ) = ((0:ℚ):ℝ) at hh
    simpa only [Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast,Rat.cast_zero] using hh
  intro x hx
  have hh := he (show euclideanCoordinates n x ∈ realSpan (kernelQ C) from hx)
  change (euclideanCoordinates n).symm (euclideanCoordinates n x) ∈ LinearMap.ker L at hh
  rwa [ContinuousLinearEquiv.symm_apply_apply] at hh

theorem projected_column_image (z : Fin n → ℤ) :
    (C.map (Int.castRingHom ℝ)).toEuclideanLin (projectedQ C (castRatVec _ z) :
      EuclideanSpace ℝ (Fin n)) = euclideanIntVector (C *ᵥ z) := by
  let P := euclideanSpan (kernelQ C)
  let x := euclideanIntVector z
  let L := (C.map (Int.castRingHom ℝ)).toEuclideanLin
  have hm : x - (Pᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin n)) ∈ P := by
    conv_lhs => rw [← orthogonal_orthogonal P]
    rw [← orthogonalProjectionOnto_eq_zero_iff]
    rw [map_sub,
      orthogonalProjectionOnto_mem_subspace_eq_self, sub_self]
  have hz : L x = L (Pᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin n)) := by
    exact sub_eq_zero.mp ((map_sub L _ _).symm.trans (LinearMap.mem_ker.mp (matrix_kills_realSpan C hm)))
  change L (Pᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin n)) = _
  rw [← hz]
  ext i
  change (∑ j, (C i j : ℝ) * castRealVec n z j) = castRealVec n (C *ᵥ z) i
  simp [Matrix.mulVec, dotProduct]

end
end Matrices
