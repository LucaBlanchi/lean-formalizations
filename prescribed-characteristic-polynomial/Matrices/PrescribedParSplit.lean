module

public import Matrices.PrescribedIntegralFlag
public import Matrices.BlockUnipotent

@[expose] public section

namespace Matrices.Prescribed
open Matrix
noncomputable section
set_option maxHeartbeats 1000000
variable {r : ℕ} (m : Fin r → ℕ) {K : Type*} [CommRing K]

abbrev BlockGL (K : Type*) [CommRing K] := ∀ i,GL (Fin (m i)) K

def blockGL : BlockGL m K →* GL (BlockIndex m) K where
  toFun g :=
    ⟨blockDiagonal' (fun i => (g i).val),blockDiagonal' (fun i => (g i).inv),
      by rw [← blockDiagonal'_mul]; simp only [Units.val_inv]; exact blockDiagonal'_one,
      by rw [← blockDiagonal'_mul]; simp only [Units.inv_val]; exact blockDiagonal'_one⟩
  map_one' := Units.ext blockDiagonal'_one
  map_mul' g h := Units.ext (blockDiagonal'_mul (fun i => (g i).val) (fun i => (h i).val))

theorem blockGL_diag (g : BlockGL m K) (i : Fin r) :
    unpackBlock (blockGL m g).val i i = (g i).val := by
  ext a b
  change blockDiagonal' (fun j => (g j).val) ⟨i,a⟩ ⟨i,b⟩ = _
  simp

theorem blockGL_upper (g : BlockGL m K) (i j : Fin r) (h : j < i) :
    unpackBlock (blockGL m g).val i j = 0 := by
  ext a b
  exact blockDiagonal'_apply_ne (fun i => (g i).val) _ _ h.ne'

theorem block_split (p : GL (BlockIndex m) K) (hp : p.val.BlockTriangular Sigma.fst) :
    ∃ (d : BlockGL m K) (u : blockUnipotent m K),p = blockGL m d * u.val := by
  have hi : p.inv.BlockTriangular Sigma.fst := by
    rw [show p.inv = p.val⁻¹ from (Matrix.inv_eq_left_inv p.inv_val).symm]
    exact Matrix.blockTriangular_inv_of_blockTriangular hp
  have h (i j) (hij : j < i) : unpackBlock p.val i j = 0 := by
    ext a b;exact @hp ⟨i,a⟩ ⟨j,b⟩ hij
  have h' (i j) (hij : j < i) : unpackBlock p.inv i j = 0 := by
    ext a b;exact @hi ⟨i,a⟩ ⟨j,b⟩ hij
  have hpq : blockMul (unpackBlock p.val) (unpackBlock p.inv) = blockOne m K :=
    flattenBlock_injective (by rw [flattenBlock_mul];exact p.val_inv)
  have hqp : blockMul (unpackBlock p.inv) (unpackBlock p.val) = blockOne m K :=
    flattenBlock_injective (by rw [flattenBlock_mul];exact p.inv_val)
  let d : BlockGL m K := fun i =>
    ⟨unpackBlock p.val i i,unpackBlock p.inv i i,
      by rw [← blockMul_diag h h',hpq,blockOne_diag],
      by rw [← blockMul_diag h' h,hqp,blockOne_diag]⟩
  let u := blockGL m d⁻¹ * p
  have hu : unpackBlock u.val = blockMul (unpackBlock (blockGL m d⁻¹).val) (unpackBlock p.val) :=
    flattenBlock_injective (by rw [flattenBlock_mul];rfl)
  have hb : u ∈ blockUnipotent m K := by
    change (∀ i j,j < i → unpackBlock u.val i j = 0) ∧ ∀ i,unpackBlock u.val i i = 1
    rw [hu]
    refine ⟨blockMul_upper (blockGL_upper m _) h,fun i => ?_⟩
    rw [blockMul_diag (blockGL_upper m _) h,blockGL_diag]
    exact (d i).inv_val
  refine ⟨d,⟨u,hb⟩,?_⟩
  change p = blockGL m d * (blockGL m d⁻¹ * p)
  rw [map_inv,mul_inv_cancel_left]

end
end Matrices.Prescribed
