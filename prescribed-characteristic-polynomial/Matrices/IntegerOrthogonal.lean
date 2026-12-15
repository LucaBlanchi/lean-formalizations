module

public import Matrices.IntegerHyperplane
public import Matrices.PrimitiveLineHeight
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section


namespace Matrices
open Submodule Module Matrix
noncomputable section

variable {n : ℕ} {v : Fin n → ℤ}

theorem euclideanIntVector_apply (z : Fin n → ℤ) (i : Fin n) :
    euclideanIntVector z i = (z i : ℝ) := by
  change ((z i : ℚ):ℝ) = (z i:ℝ)
  simp

theorem inner_integer_vector (v : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (euclideanIntVector v) x = ∑ i,(v i:ℝ)*x i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ i,x i * star (euclideanIntVector v i)) = _
  simp only [star_trivial,euclideanIntVector_apply,mul_comm]

theorem PrimitiveVector.real_hyperplane (h : PrimitiveVector v) :
    euclideanSpan (integerHyperplane v) = (span ℝ ({euclideanIntVector v} : Set _))ᗮ := by
  let ψ : (Fin n → ℝ) →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ (castRealVec n v)
  have hs : realSpan (integerHyperplane v) ≤ LinearMap.ker ψ := by
    apply span_le.mpr
    rintro _ ⟨x,rfl⟩
    change (∑ i,(((v i:ℚ):ℝ))*(x.val i:ℝ)) = 0
    exact_mod_cast x.property
  have hp : euclideanSpan (integerHyperplane v) ≤ (span ℝ ({euclideanIntVector v} : Set _))ᗮ := by
    intro x hx
    apply mem_orthogonal_singleton_iff_inner_right.mpr
    rw [inner_integer_vector]
    have he := hs hx
    change (∑ i,(((v i:ℚ):ℝ))*x i) = 0 at he
    simpa only [Rat.cast_intCast] using he
  have hv : euclideanIntVector v ≠ 0 := by
    intro he
    apply h.ne_zero
    funext i
    have hi := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) he
    rw [euclideanIntVector_apply] at hi
    have hi' : (v i:ℝ)=0 := by simpa using hi
    exact Int.cast_eq_zero.mp hi'
  have hd : finrank ℝ (euclideanSpan (integerHyperplane v)) = n-1 :=
    (euclideanSpan_finrank _).trans h.hyperplane_finrank
  have ho := (span ℝ ({euclideanIntVector v} : Set _)).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hv] at ho
  simp only [finrank_euclideanSpace_fin] at ho
  apply eq_of_le_of_finrank_le hp
  rw [hd]
  omega

end
end Matrices
