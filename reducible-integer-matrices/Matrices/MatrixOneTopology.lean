module

public import Matrices.MatrixProductTopology

@[expose] public section

namespace Matrices
open Matrix
noncomputable section

variable (R : Type*) [CommRing R] [TopologicalSpace R]

def matrixOneRingEquiv : Matrix (Fin 1) (Fin 1) R ≃+* R where
  toFun M := M 0 0
  invFun x := fun _ _ => x
  left_inv M := by ext i j;rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
  right_inv _ := rfl
  map_mul' M N := by simp [Matrix.mul_apply]
  map_add' _ _ := rfl

def matrixOneContinuousEquiv : Matrix (Fin 1) (Fin 1) R ≃ₜ* R where
  __ := (matrixOneRingEquiv R).toMulEquiv
  continuous_toFun := continuous_apply_apply 0 0
  continuous_invFun := continuous_pi fun _ => continuous_pi fun _ => continuous_id

def matrixOneUnitsEquiv : (Matrix (Fin 1) (Fin 1) R)ˣ ≃ₜ* Rˣ :=
  Units.mapContinuousMulEquiv (matrixOneContinuousEquiv R)

end
end Matrices
