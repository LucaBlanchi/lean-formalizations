module

public import Proofs.BinaryCirculant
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

def decode (n : ℕ) (u : Fin m) :=
  if u.val<n then u.val else u.val+n-m

theorem decoded (h : 2*n ≤ m) (hm : n ≤ m) (i j : Fin n) :
    decode n (Fin.castLE hm j - Fin.castLE hm i) = (j-i).val := by
  by_cases he : i ≤ j
  · have hh : Fin.castLE hm i ≤ Fin.castLE hm j := he
    rw [decode,Fin.sub_val_of_le hh,Fin.sub_val_of_le he,Fin.val_castLE,Fin.val_castLE]
    split <;> omega
  rw [decode,Fin.val_sub,Fin.val_sub,Fin.val_castLE,Fin.val_castLE,
    Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  split <;> omega

def sectionDFT (h : n ≤ m) (w : ℂ) := (dft m w).submatrix (Fin.castLE h) id

variable [NeZero n] [NeZero m] {w : ℂ}

theorem embedded (hw : IsPrimitiveRoot w m) (h : 2*n ≤ m) (hm : n ≤ m)
    (hr : r ≤ n) (a : Word) :
    ∃ d : Fin m → ℂ, wave (cycle n) r a =
      sectionDFT hm w * diagonal d * (sectionDFT hm w)ᴴ := by
  let f := fun u : Fin m => if decode n u<r then (a (decode n u):ℂ) else 0
  have he : wave (cycle n) r a = (circulant f).submatrix (Fin.castLE hm) (Fin.castLE hm) := by
    ext i j
    rw [wave_entry _ hr]
    simp only [submatrix_apply,circulant,of_apply,f,decoded h hm]
  refine ⟨spectrumC w f,?_⟩
  rw [he,circulant_diag hw,sectionDFT,conjTranspose_submatrix]
  ext i j
  simp only [Matrix.mul_apply,submatrix_apply,id_eq]


end Binary

end ManovaMoments
