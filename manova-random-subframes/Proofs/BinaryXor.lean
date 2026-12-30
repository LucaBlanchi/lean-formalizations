module

public import Proofs.BinaryWalsh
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


def addBits (x y : Cube n) : Cube n := fun i => x i ^^ y i

def empty (n : ℕ) : Cube n := fun _ => false

@[simp] theorem add_empty (x : Cube n) : addBits x (empty n) = x := by
  ext i; simp [addBits,empty]

theorem add_invol (x : Cube n) : Involutive (addBits x) := by
  intro y; ext i; simp [addBits]

theorem add_flip (j : Fin n) (x y : Cube n) :
    addBits (flipBit j x) y = flipBit j (addBits x y) := by
  ext i
  by_cases h : i=j
  · subst i; simp [addBits]
  simp [addBits,flipBit,h]

theorem sign_add (x y : Bool) : sign (x ^^ y) = sign x * sign y := by
  cases x <;> cases y <;> simp [sign]

theorem parity_add (x y : Cube n) : parity (addBits x y) = parity x * parity y := by
  simp [parity,addBits,sign_add,prod_mul_distrib]

theorem witness (i : Fin (2*m+1)) (y : Cube (2*m+1)) (hy : y ≠ empty _)
    (hi : y i = false) : ∃ j ≠ i, parity y * sign (y j) = -1 := by
  by_contra! h
  have he (j) (hj : j≠i) : sign (y j) = parity y := by
    have hs := parity_sq y
    have hf := h j hj
    rcases sq_eq_one_iff.mp hs with e|e <;> cases ht : y j <;> simp_all [sign]
  have hp : parity y = 1 := by
    calc
      parity y = sign (y i) * ∏ j ∈ univ.erase i, sign (y j) :=
        (mul_prod_erase _ _ (mem_univ i)).symm
      _ = sign (y i) * ∏ _j ∈ univ.erase i, parity y := by
        congr 1; exact prod_congr rfl fun j hj => he j (mem_erase.mp hj).1
      _ = 1 := by
        rw [hi,prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
          Nat.add_sub_cancel,pow_mul,parity_sq,one_pow,mul_one]; rfl
  apply hy
  ext j
  by_cases hj : j=i
  · subst j; exact hi
  have ht := he j hj
  cases hv : y j <;> simp_all [sign,empty]

theorem square_sum (f : Cube n → ℂ) :
    (∑ z, f z)^2 = ∑ y, ∑ z, f z * f (addBits z y) := by
  rw [sum_comm,pow_two,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [←mul_sum]
  exact congrArg (f z * ·) (Equiv.sum_comp (add_invol z).toPerm f).symm


end Binary

end ManovaMoments
