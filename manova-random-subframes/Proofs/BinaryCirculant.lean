module

public import Proofs.BinaryFFT
public import Proofs.BinaryCycle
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
variable [NeZero n] {w : ℂ}

def circulant (f : Fin n → ℂ) : Mat (Fin n) :=
  of fun i j => f (j-i)

def spectrumC (w : ℂ) (f : Fin n → ℂ) (j : Fin n) :=
  ∑ k, f k*w^(k.val*j.val)

omit [NeZero n] in
theorem dft_add (hw : w^n=1) (i j k : Fin n) :
    dft n w (i+k) j = dft n w i j * w^(k.val*j.val) := by
  simp only [dft,of_apply,Fin.val_add,pow_mul,periodic hw,pow_add,mul_pow]
  ring

theorem circulant_diag (hw : IsPrimitiveRoot w n) (f : Fin n → ℂ) :
    circulant f = dft n w * diagonal (spectrumC w f) * (dft n w)ᴴ := by
  have he : circulant f*dft n w = dft n w*diagonal (spectrumC w f) := by
    ext i j
    rw [Matrix.mul_apply,Matrix.mul_diagonal,spectrumC,mul_sum]
    rw [←Equiv.sum_comp (Equiv.addLeft i)]
    refine sum_congr rfl fun k _ => ?_
    change f (i+k-i)*dft n w (i+k) j = _
    rw [add_sub_cancel_left,dft_add hw.pow_eq_one]
    ring
  rw [←he,Matrix.mul_assoc,dft_unit (NeZero.pos n) hw,Matrix.mul_one]


end Binary

end ManovaMoments
