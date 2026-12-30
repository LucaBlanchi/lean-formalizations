module

public import Proofs.BinarySigns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Binary
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m n d r k : ℕ}


def C (i : Fin n) (b : Bool) : Mat (Cube n) :=
  of fun x y => if x i=b then prefixSign i x * (1:Mat (Cube n)) (flipBit i x) y else 0

theorem C_apply (i : Fin n) (b) (x y) :
    C i b x y = if x i=b then prefixSign i x * (1:Mat (Cube n)) (flipBit i x) y else 0 := rfl

theorem C_mul (i : Fin n) (b) (A : Mat (Cube n)) (x y) :
    (C i b * A) x y = if x i=b then prefixSign i x * A (flipBit i x) y else 0 := by
  by_cases h : x i=b <;> simp [Matrix.mul_apply,C_apply,h,one_apply]

theorem C_star (i : Fin n) (b) : (C i b)ᴴ = C i (!b) := by
  ext x y
  have he : flipBit i y=x ↔ flipBit i x=y := (invol i).eq_iff.trans eq_comm
  by_cases h : flipBit i x=y
  · subst y; simp [C_apply,one_apply,invol i x,toggle_prefix]; split <;> first | exact prefixSign_star i x | exact map_zero _
  simp [C_apply,one_apply,h,he]

theorem C_square (i : Fin n) (b) : C i b * C i b = 0 := by
  ext x y
  cases h : x i <;> cases b <;> simp [C_mul,C_apply,h]

theorem C_diag (i : Fin n) (b) :
    C i b * C i (!b) + C i (!b) * C i b = 1 := by
  ext x y
  have hs := prefixSign_sq i x
  rw [pow_two] at hs
  cases h : x i <;> cases b <;> simp [C_mul,C_apply,h,toggle_prefix,←mul_assoc,hs] <;> rw [invol i x]

theorem flip_comm (i j : Fin n) (h : i ≠ j) (x : Cube n) :
    flipBit j (flipBit i x) = flipBit i (flipBit j x) := by
  ext l
  by_cases h1 : l=i
  · subst l; simp [flip_ne _ h.symm]
  by_cases h2 : l=j
  · subst l; simp [flip_ne _ h]
  simp [flipBit,h1,h2]

theorem C_anti (i j : Fin n) (h : i≠j) (b c) :
    C i b * C j c = -(C j c * C i b) := by
  ext x y
  rw [C_mul,Matrix.neg_apply,C_mul,C_apply,C_apply,flip_ne _ h,flip_ne _ h.symm,
    toggle_prefix,toggle_prefix,flip_comm _ _ h]
  rcases h.lt_or_gt with he|he <;>
    by_cases h1 : x i=b <;> by_cases h2 : x j=c <;> simp [h1,h2,he,he.not_gt] <;> ring


end Binary

end ManovaMoments
