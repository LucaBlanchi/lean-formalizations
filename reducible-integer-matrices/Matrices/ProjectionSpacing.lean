module

public import Matrices.IntegerOrthogonal
public import Matrices.LineProjection
public import Matrices.ProjectedHeight

@[expose] public section


namespace Matrices
open Submodule Module
noncomputable section

variable {n : ℕ} {v : Fin n → ℤ}

/-- The normal vector in the one-dimensional projected space. -/
def hyperplaneNormal (h : PrimitiveVector v) : (euclideanSpan (integerHyperplane v))ᗮ :=
  ⟨euclideanIntVector v,by
    rw [h.real_hyperplane,orthogonal_orthogonal]
    exact mem_span_singleton_self _⟩

def hyperplaneSpacing (h : PrimitiveVector v) : (euclideanSpan (integerHyperplane v))ᗮ :=
  (‖euclideanIntVector v‖^2)⁻¹ • hyperplaneNormal h

theorem PrimitiveVector.normal_ne_zero (h : PrimitiveVector v) : hyperplaneNormal h ≠ 0 := by
  intro he
  apply h.ne_zero
  funext i
  have hi := congrArg (fun x : (euclideanSpan (integerHyperplane v))ᗮ => x.val i) he
  rw [show (hyperplaneNormal h).val = euclideanIntVector v from rfl,euclideanIntVector_apply] at hi
  have hi' : (v i:ℝ)=0 := by simpa using hi
  exact Int.cast_eq_zero.mp hi'

/-- Projection of an integral vector is an integral multiple of the normal spacing. -/
theorem PrimitiveVector.projection_spacing (h : PrimitiveVector v) (z : Fin n → ℤ) :
    (euclideanSpan (integerHyperplane v))ᗮ.orthogonalProjectionOnto (euclideanIntVector z) =
      (∑ i,v i*z i) • hyperplaneSpacing h := by
  apply Subtype.ext
  have hp := congrArg (fun P : Submodule ℝ (EuclideanSpace ℝ (Fin n)) => P.starProjection (euclideanIntVector z))
    (show (euclideanSpan (integerHyperplane v))ᗮ = span ℝ ({euclideanIntVector v} : Set _) from by
      rw [h.real_hyperplane,orthogonal_orthogonal])
  have hv : euclideanIntVector v ≠ 0 := by
    exact fun he => h.normal_ne_zero (Subtype.ext he)
  rw [line_starProjection _ hv,inner_integer_vector] at hp
  change (euclideanSpan (integerHyperplane v))ᗮ.starProjection (euclideanIntVector z) = _
  rw [hp]
  change ((∑ i,(v i:ℝ)*(euclideanIntVector z) i)/‖euclideanIntVector v‖^2) • euclideanIntVector v =
    (∑ i,v i*z i) • ((‖euclideanIntVector v‖^2)⁻¹ • euclideanIntVector v)
  rw [← Int.cast_smul_eq_zsmul ℝ,smul_smul]
  simp only [euclideanIntVector_apply,div_eq_mul_inv]
  congr 1
  push_cast
  rfl

end
end Matrices
