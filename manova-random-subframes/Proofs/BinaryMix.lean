module

public import Proofs.BinaryClifford
public import Proofs.BinaryBent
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


def L (n : ℕ) : Mat (Cube n) := H n * diagonal quad

theorem L_mul (n : ℕ) : L n * (L n)ᴴ = (2^n:ℂ) • 1 := by
  have he : (diagonal quad:Mat (Cube n)) * (diagonal quad)ᴴ = 1 := by
    ext x y
    rw [diagonal_mul,conjTranspose_apply,diagonal_apply,one_apply]
    by_cases h : x=y
    · subst y
      simp only [↓reduceIte,quad_star,←pow_two,quad_sq]
    simp [h,Ne.symm h]
  unfold L
  rw [conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc (diagonal quad),he,
    Matrix.one_mul,H_mul]

def term (i : Fin n) (b : Bool) (x y z : Cube n) :=
  if z i=b then chi x z * quad z * (prefixSign i z * chi y (flipBit i z)) else 0

theorem bent (i : Fin n) (b : Bool) (x y : Cube n) :
    Bent i b (term i b x y) := by
  constructor
  · intro z
    unfold term
    split <;> simp [mul_pow]
  intro j hj
  refine ⟨sign (x j) * sign (y j) * (if j < i then -1 else 1),by split <;> simp [mul_pow],?_⟩
  intro z
  unfold term
  rw [flip_ne _ hj,toggle_chi,toggle_quad,toggle_prefix,flip_comm _ _ hj,toggle_chi j]
  split <;> ring

def mixed (i : Fin n) (b : Bool) := L n * C i b * H n

theorem mixed_sign (i : Fin (2*m+1)) (b : Bool) (x y : Cube (2*m+1)) :
    mixed i b x y = 2^m ∨ mixed i b x y = -(2^m) := by
  have he : mixed i b x y = ∑ z, term i b x y z := by
    unfold mixed
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    refine sum_congr rfl fun z _ => ?_
    rw [L,Matrix.mul_diagonal,C_mul,H_apply,H_apply,chi_comm _ y]
    unfold term
    split <;> simp
  rw [he]
  exact (bent i b x y).dense


end Binary

end ManovaMoments
