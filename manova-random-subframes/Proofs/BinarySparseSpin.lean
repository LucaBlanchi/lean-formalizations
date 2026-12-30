module

public import Proofs.BinaryWalshCost
public import Proofs.BinaryTensor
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

theorem sparse_spin (d : Fin n → ι → ℂ) (b : Bool) :
    Circuit (spin (fun i => diagonal (d i)) b)
      (2*Fintype.card (ι × Cube n)*n) := by
  apply Circuit.sparse
  rintro ⟨i,x⟩
  refine ⟨univ.image (fun l => (i,flipBit l x)),card_image_le.trans (by simp),?_⟩
  rintro ⟨j,y⟩ h
  rw [spin,Matrix.sum_apply]
  refine sum_eq_zero fun l hl => ?_
  have he : (i,flipBit l x) ≠ (j,y) := fun hh =>
    h (mem_image.mpr ⟨l,hl,hh⟩)
  by_cases hi : i=j
  · subst j
    have hh : flipBit l x ≠ y := by simpa using he
    simp [C_apply,one_apply,hh]
  simp [hi]

omit [Fintype ι] [DecidableEq ι] in
theorem spin_factor (U : Matrix ι κ ℂ) (d : Fin n → κ → ℂ) (b : Bool) :
    spin (fun i => U*diagonal (d i)*Uᴴ) b =
      U ⊗ₖ (1:Mat (Cube n)) * spin (fun i => diagonal (d i)) b *
        (U ⊗ₖ (1:Mat (Cube n)))ᴴ := by
  simp only [spin,conjTranspose_kronecker,conjTranspose_one,Matrix.mul_sum,Matrix.sum_mul,
    ←mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]


end Binary

end ManovaMoments
