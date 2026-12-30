module

public import Proofs.BinaryMix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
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


open scoped Kronecker
def spin (A : Fin n → Mat ι) (b : Bool) : Mat (ι × Cube n) :=
  ∑ i, A i ⊗ₖ C i b

omit [Fintype ι] [DecidableEq ι] in
theorem spin_star (A : Fin n → Mat ι) (b : Bool) :
    (spin A b)ᴴ = spin (fun i => (A i)ᴴ) (!b) := by
  simp [spin,conjTranspose_sum,conjTranspose_kronecker,C_star]

omit [DecidableEq ι] in
theorem spin_left (S : Mat ι) (A : Fin n → Mat ι) (b : Bool) :
    S ⊗ₖ (1:Mat (Cube n)) * spin A b = spin (fun i => S * A i) b := by
  simp only [spin,Finset.mul_sum,←mul_kronecker_mul,Matrix.one_mul]

omit [DecidableEq ι] in
theorem spin_right (S : Mat ι) (A : Fin n → Mat ι) (b : Bool) :
    spin A b * S ⊗ₖ (1:Mat (Cube n)) = spin (fun i => A i * S) b := by
  simp only [spin,Finset.sum_mul,←mul_kronecker_mul,Matrix.mul_one]

omit [DecidableEq ι] in
theorem spin_swap (A B : Fin n → Mat ι) (b c : Bool)
    (h : ∀ i j, A i * B j = B j * A i) :
    spin A b * spin B c + spin B c * spin A b =
    ∑ i, (A i * B i) ⊗ₖ (C i b * C i c + C i c * C i b) := by
  simp only [spin,Finset.sum_mul,Finset.mul_sum,←mul_kronecker_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_add_distrib,sum_eq_single i]
  · rw [h,kronecker_add]
  · intro j _ hj
    rw [h,←kronecker_add,C_anti _ _ hj,neg_add_cancel,kronecker_zero]
  simp

omit [DecidableEq ι] in
theorem spin_sq (A : Fin n → Mat ι) (h : ∀ i j, A i * A j = A j * A i) (b : Bool) :
    spin A b * spin A b = 0 := by
  have he := spin_swap A A b b h
  simp only [C_square,add_zero,kronecker_zero,sum_const_zero] at he
  ext i j
  have hh := congrArg (fun M => M i j) he
  simp only [Matrix.add_apply,Matrix.zero_apply] at hh
  rw [Matrix.zero_apply]
  linear_combination hh/2

omit [DecidableEq ι] in
theorem spin_norm (A : Fin n → Mat ι) (h : ∀ i j, A i * (A j)ᴴ = (A j)ᴴ * A i) (b : Bool) :
    spin A b * (spin A b)ᴴ + (spin A b)ᴴ * spin A b =
    (∑ i, A i * (A i)ᴴ) ⊗ₖ (1:Mat (Cube n)) := by
  rw [spin_star,spin_swap _ _ _ _ h]
  simp only [C_diag]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.sum_apply,kronecker_apply,Finset.sum_mul]


end Binary

end ManovaMoments
