module

public import Matrices.PrescribedWindows
public import Matrices.BlockUnipotentCoordinates

@[expose] public section

namespace Matrices.Prescribed
open Matrix
noncomputable section

variable {R : Type*} [CommRing R] {r : ℕ} {m : Fin r → ℕ}

def upperConj (M : BlockFamily m R) (u : blockUnipotent m R) : BlockFamily m R :=
  unpackBlock (u.val.inv * flattenBlock M * u.val.val)

theorem upperConj_explicit (M : BlockFamily m R) (u : blockUnipotent m R) :
    upperConj M u = blockMul (blockMul (unpackBlock (u⁻¹).val.val) M) (unpackBlock u.val.val) := by
  apply flattenBlock_injective
  rw [flattenBlock_mul,flattenBlock_mul]
  rfl

theorem upperConj_upper (M : BlockFamily m R) (u : blockUnipotent m R)
    (hM : ∀ i j, j < i → M i j = 0) : ∀ i j, j < i → upperConj M u i j = 0 := by
  rw [upperConj_explicit]
  exact blockMul_upper (blockMul_upper (u⁻¹).property.1 hM) u.property.1

theorem upperConj_recurs (M : BlockFamily m R) (u : blockUnipotent m R)
    (hM : ∀ i j, j < i → M i j = 0) :
    BlockRecurs (unpackBlock (u⁻¹).val.val) M (upperConj M u) := by
  apply blockRecurs_of_mul (u⁻¹).property.1 hM (upperConj_upper M u hM) (u⁻¹).property.2
  have he : blockMul (unpackBlock (u⁻¹).val.val) M =
      blockMul (upperConj M u) (unpackBlock (u⁻¹).val.val) := by
    apply flattenBlock_injective
    rw [flattenBlock_mul,flattenBlock_mul]
    change u.val.inv * flattenBlock M = (u.val.inv * flattenBlock M * u.val.val) * u.val.inv
    rw [Matrix.mul_assoc _ u.val.val,u.val.val_inv,Matrix.mul_one]
  exact fun i j => congrFun (congrFun he i) j

theorem upperConj_mul (M : BlockFamily m R) (u v : blockUnipotent m R) :
    upperConj M (u*v) = upperConj (upperConj M u) v := by
  apply flattenBlock_injective
  change v.val.inv * u.val.inv * flattenBlock M * (u.val.val * v.val.val) =
    v.val.inv * (u.val.inv * flattenBlock M * u.val.val) * v.val.val
  simp only [Matrix.mul_assoc]

end
end Matrices.Prescribed
