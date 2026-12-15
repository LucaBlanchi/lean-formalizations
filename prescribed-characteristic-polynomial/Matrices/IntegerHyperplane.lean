module

public import Matrices.PrimitiveVector
public import Matrices.EuclideanSection
public import Matrices.Successive
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section


namespace Matrices
open Submodule Module Matrix
noncomputable section

variable {n : ℕ}

def integerDot (v : Fin n → ℤ) : (Fin n → ℚ) →ₗ[ℚ] ℚ :=
  dotProductBilin ℚ ℚ (castRatVec (Fin n) v)

def integerHyperplane (v : Fin n → ℤ) := LinearMap.ker (integerDot v)

@[simp] theorem mem_integerHyperplane {v : Fin n → ℤ} {x : Fin n → ℚ} :
    x ∈ integerHyperplane v ↔ ∑ i,(v i:ℚ)*x i=0 := Iff.rfl

def orthogonalLastMinimum (v : Fin n → ℤ) :=
  successive (euclideanSection (integerHyperplane v)) (n-2)

theorem PrimitiveVector.dot_surjective {v : Fin n → ℤ} (h : PrimitiveVector v) :
    Function.Surjective (integerDot v) := by
  obtain ⟨w,hw⟩ := h
  have hw' : ∑ i,v i*w i=1 := by simpa only [mul_comm] using hw
  have hd : integerDot v (castRatVec (Fin n) w)=1 := by
    change (∑ i,(v i:ℚ)*(w i:ℚ))=1
    exact_mod_cast hw'
  intro q
  refine ⟨q • castRatVec (Fin n) w,?_⟩
  rw [map_smul,hd,smul_eq_mul,mul_one]

theorem PrimitiveVector.hyperplane_finrank {v : Fin n → ℤ} (h : PrimitiveVector v) :
    finrank ℚ (integerHyperplane v) = n-1 := by
  have hr : LinearMap.range (integerDot v)=⊤ := LinearMap.range_eq_top.mpr h.dot_surjective
  have he := (integerDot v).finrank_range_add_finrank_ker
  rw [hr,finrank_top] at he
  simp only [finrank_self,finrank_pi,Fintype.card_fin] at he
  change 1 + finrank ℚ (integerHyperplane v)=n at he
  omega

end
end Matrices
