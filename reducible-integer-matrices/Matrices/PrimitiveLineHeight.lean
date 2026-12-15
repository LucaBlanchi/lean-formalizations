module

public import Matrices.PrimitiveVector
public import Matrices.LineCovolume
public import Matrices.RationalHeightBound

@[expose] public section


namespace Matrices
open Submodule Module MeasureTheory
noncomputable section

variable {n : ℕ} {v : Fin n → ℤ}

def integerLine (v : Fin n → ℤ) := span ℚ ({castRatVec (Fin n) v} : Set (Fin n → ℚ))

theorem PrimitiveVector.line_mem (_h : PrimitiveVector v) : euclideanIntVector v ∈ euclideanSpan (integerLine v) := by
  change euclideanCoordinates n (euclideanIntVector v) ∈ realSpan (integerLine v)
  rw [euclideanIntVector,ContinuousLinearEquiv.apply_symm_apply]
  apply (rationalToReal_mem_realSpan _).mpr
  exact mem_span_singleton_self _

def primitiveLineVector (h : PrimitiveVector v) : euclideanSpan (integerLine v) :=
  ⟨euclideanIntVector v,h.line_mem⟩

theorem PrimitiveVector.line_section (h : PrimitiveVector v) :
    euclideanSection (integerLine v) = span ℤ ({primitiveLineVector h} : Set (euclideanSpan (integerLine v))) := by
  ext y
  constructor
  · intro hy
    have hy' : euclideanCoordinates n y.val ∈ realIntegerLattice n := hy
    obtain ⟨z,hz⟩ := mem_realIntegerLattice.mp hy'
    have hp : castRatVec (Fin n) z ∈ integerLine v := by
      apply (rationalToReal_mem_realSpan _).mp
      change castRealVec n z ∈ realSpan (integerLine v)
      rw [hz]
      exact y.property
    obtain ⟨q,hq⟩ := mem_span_singleton.mp hp
    obtain ⟨m,_,hm⟩ := h.integral_multiple z hq
    apply mem_span_singleton.mpr
    refine ⟨m,?_⟩
    apply Subtype.ext
    apply (euclideanCoordinates n).injective
    change euclideanCoordinates n (m • euclideanIntVector v) = euclideanCoordinates n y.val
    rw [show euclideanCoordinates n (m • euclideanIntVector v) =
      m • euclideanCoordinates n (euclideanIntVector v) from
      ((euclideanCoordinates n).toLinearMap.restrictScalars ℤ).map_smul m _,
      euclideanIntVector,ContinuousLinearEquiv.apply_symm_apply,← hz,hm,map_smul]
  · intro hy
    obtain ⟨m,rfl⟩ := mem_span_singleton.mp hy
    apply (euclideanSection (integerLine v)).smul_mem
    change euclideanCoordinates n (euclideanIntVector v) ∈ realIntegerLattice n
    rw [euclideanIntVector,ContinuousLinearEquiv.apply_symm_apply]
    exact mem_realIntegerLattice.mpr ⟨v,rfl⟩

theorem PrimitiveVector.line_height (h : PrimitiveVector v) :
    rationalHeight (integerLine v) = ‖euclideanIntVector v‖ := by
  have hv : castRatVec (Fin n) v ≠ 0 := by
    intro he
    apply h.ne_zero
    apply castRatVec_injective
    simpa using he
  have hd : finrank ℝ (euclideanSpan (integerLine v)) = 1 :=
    (euclideanSpan_finrank _).trans (finrank_span_singleton hv)
  have he : primitiveLineVector h ≠ 0 := by
    intro he
    apply h.ne_zero
    funext i
    have he' := congrArg (fun x : euclideanSpan (integerLine v) => euclideanCoordinates n x.val i) he
    have hi : (v i:ℝ)=0 := by simpa [primitiveLineVector,euclideanIntVector] using he'
    exact Int.cast_eq_zero.mp hi
  unfold rationalHeight
  rw [h.line_section,line_covolume _ he hd]
  rfl

end
end Matrices
