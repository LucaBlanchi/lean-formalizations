module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

@[expose] public section

namespace Matrices
open Matrix
noncomputable section

variable {R : Type*} [CommRing R] {n : ℕ}

def additiveStabMat (u : Fin n → R) (Y : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Matrix.of (Fin.cons (Fin.cons 1 u) (fun i => Fin.cons 0 (Y i)))

@[simp] theorem additiveStabMat_zero (u : Fin n → R) (Y : Matrix (Fin n) (Fin n) R) :
    additiveStabMat u Y 0 0 = 1 := rfl
@[simp] theorem additiveStabMat_bottom (u : Fin n → R) (Y : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    additiveStabMat u Y i.succ 0 = 0 := by simp [additiveStabMat]
@[simp] theorem additiveStabMat_top (u : Fin n → R) (Y : Matrix (Fin n) (Fin n) R) (j : Fin n) :
    additiveStabMat u Y 0 j.succ = u j := by simp [additiveStabMat]
@[simp] theorem additiveStabMat_core (u : Fin n → R) (Y : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    additiveStabMat u Y i.succ j.succ = Y i j := by simp [additiveStabMat]

theorem additiveStabMat_det (u : Fin n → R) (Y : Matrix (Fin n) (Fin n) R) :
    (additiveStabMat u Y).det = Y.det := by
  rw [det_succ_column_zero,Fin.sum_univ_succ]
  simp
  congr 1

theorem additiveStabMat_mul (u v : Fin n → R) (Y Z : Matrix (Fin n) (Fin n) R) :
    additiveStabMat u Y * additiveStabMat v Z = additiveStabMat (v + u ᵥ* Z) (Y*Z) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [mul_apply,Fin.sum_univ_succ,vecMul,dotProduct]

def additiveStabilizer (u : Fin n → R) (Y : GL (Fin n) R) : GL (Fin (n+1)) R :=
  GeneralLinearGroup.mk'' (additiveStabMat u Y.val)
    (by rw [additiveStabMat_det]; exact (GeneralLinearGroup.det Y).isUnit)

theorem additiveStabilizer_det (u : Fin n → R) (Y : GL (Fin n) R) :
    GeneralLinearGroup.det (additiveStabilizer u Y) = GeneralLinearGroup.det Y :=
  Units.ext (additiveStabMat_det u Y.val)

theorem additiveStabilizer_mul (u v : Fin n → R) (Y Z : GL (Fin n) R) :
    additiveStabilizer u Y * additiveStabilizer v Z =
      additiveStabilizer (v + u ᵥ* Z.val) (Y*Z) :=
  Units.ext (additiveStabMat_mul u v Y.val Z.val)

end
end Matrices
