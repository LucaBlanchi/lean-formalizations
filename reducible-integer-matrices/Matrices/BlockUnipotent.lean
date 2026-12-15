module

public import Matrices.BlockTriangular
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

@[expose] public section

namespace Matrices
open Matrix
noncomputable section

variable {r : ℕ} (m : Fin r → ℕ) (R : Type*) [CommRing R]

def blockUnipotent : Subgroup (GL (BlockIndex m) R) where
  carrier := {g | (∀ i j, j < i → unpackBlock g.val i j = 0) ∧
    ∀ i, unpackBlock g.val i i = 1}
  one_mem' := by
    constructor
    · intro i j hij
      ext a b
      simp [unpackBlock,show i ≠ j by omega]
    · exact blockOne_diag m R
  mul_mem' := by
    intro g h hg hh
    have he : unpackBlock (g*h).val = blockMul (unpackBlock g.val) (unpackBlock h.val) :=
      flattenBlock_injective (by rw [flattenBlock_mul];rfl)
    change (∀ i j, j < i → unpackBlock (g*h).val i j = 0) ∧
      ∀ i, unpackBlock (g*h).val i i = 1
    rw [he]
    exact ⟨blockMul_upper hg.1 hh.1,blockMul_unit_diag hg.1 hh.1 hg.2 hh.2⟩
  inv_mem' := by
    intro g hg
    obtain ⟨V,hV,hD,hUV,_⟩ := block_upper_inverse hg.1 hg.2
    have hprod : g.val * flattenBlock V = 1 := by
      calc
        g.val * flattenBlock V = flattenBlock (blockMul (unpackBlock g.val) V) :=
          (flattenBlock_mul (unpackBlock g.val) V).symm
        _ = 1 := congrArg flattenBlock hUV
    have hi : flattenBlock V = g.inv := by
      calc
        flattenBlock V = g.inv * (g.val * flattenBlock V) := by rw [←Matrix.mul_assoc,g.inv_val,Matrix.one_mul]
        _ = g.inv := by rw [hprod,Matrix.mul_one]
    have he : unpackBlock (g⁻¹).val = V := by
      apply flattenBlock_injective
      exact hi.symm
    change (∀ i j, j < i → unpackBlock (g⁻¹).val i j = 0) ∧
      ∀ i, unpackBlock (g⁻¹).val i i = 1
    rw [he]
    exact ⟨hV,hD⟩

end
end Matrices
