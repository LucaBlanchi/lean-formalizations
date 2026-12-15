module

public import Matrices.PrescribedParSplit

@[expose] public section

namespace Matrices.Prescribed
open Matrix
noncomputable section
set_option maxHeartbeats 1000000
variable {r : ℕ} (m : Fin r → ℕ)

def blockPair (d : BlockGL m ℚ) (u : blockUnipotent m ℚ) := blockGL m d * u.val

theorem blockPair_diag (d : BlockGL m ℚ) (u : blockUnipotent m ℚ) (i : Fin r) :
    unpackBlock (blockPair m d u).val i i = (d i).val := by
  have he : unpackBlock (blockPair m d u).val =
      blockMul (unpackBlock (blockGL m d).val) (unpackBlock u.val.val) :=
    flattenBlock_injective (by rw [flattenBlock_mul]; rfl)
  rw [he,blockMul_diag (blockGL_upper m _) u.property.1,blockGL_diag,u.property.2,Matrix.mul_one]

theorem blockPair_injective {d d' : BlockGL m ℚ} {u u' : blockUnipotent m ℚ}
    (h : blockPair m d u = blockPair m d' u') : d=d' ∧ u=u' := by
  have hd : d=d' := by
    funext i
    apply Units.ext
    rw [← blockPair_diag m d u i,h,blockPair_diag]
  subst d'
  exact ⟨rfl,Subtype.ext (mul_left_cancel h)⟩

abbrev BMat := Matrix (BlockIndex m) (BlockIndex m) ℚ

def rotate (A : BMat m) (η : GL (BlockIndex m) ℚ) := η.inv * A * η.val

theorem rotate_injective (η : GL (BlockIndex m) ℚ) : Function.Injective (fun A => rotate m A η) := by
  intro A B h
  have hh := congrArg (fun M => η.val * M * η.inv) h
  simp only [rotate,← Matrix.mul_assoc,η.val_inv,Matrix.one_mul] at hh
  simpa only [Matrix.mul_assoc,η.val_inv,Matrix.mul_one] using hh

variable {α β : Type*}

abbrev Multipliers (α β : Type*) := α × β × blockUnipotent m ℚ

def movement (η : α → GL (BlockIndex m) ℚ) (d : β → BlockGL m ℚ)
    (z : Multipliers m α β) := η z.1 * blockPair m (d z.2.1) z.2.2

theorem movement_unique {A : α → BMat m} (ha : Function.Injective A)
    (η : α → GL (BlockIndex m) ℚ) {d : β → BlockGL m ℚ} (hd : Function.Injective d)
    (a b : Multipliers m α β)
    (he : rotate m (A a.1) (movement m η d a) = rotate m (A b.1) (movement m η d b))
    (hf : movement m η d a = movement m η d b) : a = b := by
  rw [hf] at he
  have hh := ha (rotate_injective m _ he)
  unfold movement at hf
  rw [hh] at hf
  obtain ⟨h₁,h₂⟩ := blockPair_injective m (mul_left_cancel hf)
  exact Prod.ext hh (Prod.ext (hd h₁) h₂)

end
end Matrices.Prescribed
