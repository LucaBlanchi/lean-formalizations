module

public import Proofs.BinaryDesign
public import Mathlib.Algebra.Ring.Fin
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


open scoped Fin.CommRing
variable [NeZero n]

def cycle (n : ℕ) [NeZero n] : Mat (Fin n) :=
  of fun i j => (1:Mat (Fin n)) (i+1) j

theorem cycle_apply (i j : Fin n) : cycle n i j = (1:Mat (Fin n)) (i+1) j := rfl

theorem cycle_mul (A : Mat (Fin n)) (i j : Fin n) :
    (cycle n * A) i j = A (i+1) j := by
  simp [Matrix.mul_apply,cycle_apply,one_apply]

theorem cycle_unit (n : ℕ) [NeZero n] : cycle n * (cycle n)ᴴ = 1 := by
  ext i j; simp [cycle_mul,conjTranspose_apply,cycle_apply,one_apply,eq_comm]

theorem cycle_pow (k : ℕ) (i j : Fin n) :
    (cycle n ^ k) i j = (1:Mat (Fin n)) (i+(k:Fin n)) j := by
  induction k generalizing i with
  | zero => rw [pow_zero,Nat.cast_zero,add_zero]
  | succ k ih => rw [pow_succ',cycle_mul,ih,Nat.cast_succ,add_assoc,add_comm 1]

theorem cycle_entry (k : ℕ) (hk : k<n) (i j : Fin n) :
    (cycle n ^ k) i j = if (j-i).val=k then 1 else 0 := by
  have he : i+(k:Fin n)=j ↔ (j-i).val=k := by
    rw [←eq_comm,←sub_eq_iff_eq_add',Fin.ext_iff,Fin.val_natCast,Nat.mod_eq_of_lt hk]
  simp only [cycle_pow,one_apply,he]

theorem wave_entry (a : Word) (hr : r ≤ n) (i j : Fin n) :
    wave (cycle n) r a i j = if (j-i).val < r then (a (j-i).val:ℂ) else 0 := by
  rw [wave,Matrix.sum_apply]
  have he : ∀ k ∈ range r, ((a k:ℂ) • cycle n ^ k) i j =
      if (j-i).val=k then (a k:ℂ) else 0 := by
    intro k hk
    simp [Matrix.smul_apply,cycle_entry _ ((mem_range.mp hk).trans_le hr),mul_ite]
  rw [sum_congr rfl he]
  simp

theorem rev_diff (i j : Fin n) : i-(j+1) = Fin.rev (j-i) := by
  have he : j-i + Fin.rev (j-i) + 1 = 0 := by
    calc
      _ = (((j-i).val + (Fin.rev (j-i)).val + 1:ℕ) : Fin n) := by rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,Fin.cast_val_eq_self,Fin.cast_val_eq_self]
      _ = 0 := by
        rw [show (j-i).val + (Fin.rev (j-i)).val+1=n by rw [Fin.val_rev];omega,
          Fin.natCast_self]
  generalize Fin.rev (j-i) = k at *
  linear_combination -he

theorem wave_back (a : Word) (hr : r ≤ n) (i j : Fin n) :
    ((wave (cycle n) r a)ᴴ * (cycle n)ᴴ) i j =
    if (Fin.rev (j-i)).val < r then (a (Fin.rev (j-i)).val:ℂ) else 0 := by
  rw [←conjTranspose_mul,conjTranspose_apply,cycle_mul,wave_entry _ hr,rev_diff]
  split <;> simp


end Binary

end ManovaMoments
