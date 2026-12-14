module

public import AiMath.QuantumQueryPhysical
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

noncomputable def euclideanUnitaryMatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : EuclideanSpace ℂ κ≃ₗᵢ[ℂ]EuclideanSpace ℂ κ) : Matrix κ κ ℂ :=
  U.toMatrix (EuclideanSpace.basisFun κ ℂ).toBasis (EuclideanSpace.basisFun κ ℂ).toBasis

 theorem euclideanUnitaryMatrix_unitary {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : EuclideanSpace ℂ κ≃ₗᵢ[ℂ]EuclideanSpace ℂ κ) :
    (euclideanUnitaryMatrix U)ᴴ*euclideanUnitaryMatrix U=1 := by
  have hh := U.toMatrix_mem_unitaryGroup (EuclideanSpace.basisFun κ ℂ) (EuclideanSpace.basisFun κ ℂ)
  exact (Matrix.mem_unitaryGroup_iff').mp hh

 theorem euclideanUnitaryMatrix_action {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : EuclideanSpace ℂ κ≃ₗᵢ[ℂ]EuclideanSpace ℂ κ) (v : κ→ℂ) :
    euclideanUnitaryMatrix U*ᵥv=(U (WithLp.toLp 2 v)).ofLp := by
  have hh := LinearMap.toMatrix_mulVec_repr (EuclideanSpace.basisFun κ ℂ).toBasis
    (EuclideanSpace.basisFun κ ℂ).toBasis U.toLinearEquiv.toLinearMap (WithLp.toLp 2 v)
  have hr (w : EuclideanSpace ℂ κ) :
      ⇑((EuclideanSpace.basisFun κ ℂ).toBasis.repr w)=w.ofLp := by
    funext i
    rw [OrthonormalBasis.coe_toBasis_repr_apply]
    rfl
  rw [hr,hr] at hh
  exact hh

#print axioms euclideanUnitaryMatrix_unitary
#print axioms euclideanUnitaryMatrix_action
end AiMath.Quantum
