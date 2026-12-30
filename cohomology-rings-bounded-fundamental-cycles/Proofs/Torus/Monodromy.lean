module
public import Proofs.Torus.Exterior
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
@[expose] public noncomputable section
namespace ProductRigidity.Torus
open Function
open scoped Classical

open Matrix Polynomial

def monodromy (u v : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of (fun i j => columns u v j i)

lemma block {R : Type} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R)
    (h20 : M 2 0 = 0) (h30 : M 3 0 = 0) (h21 : M 2 1 = 0) (h31 : M 3 1 = 0) :
    M.det = (M 0 0*M 1 1-M 1 0*M 0 1)*(M 2 2*M 3 3-M 2 3*M 3 2) := by
  rw [det_succ_column_zero,Fin.sum_univ_four]
  simp only [h20,h30,mul_zero,zero_mul,add_zero,det_fin_three,submatrix_apply]
  norm_num [Fin.succAbove, Fin.reduceFinMk, h20,h30,h21,h31]
  ring

theorem characteristic_proof (u v : ℤ) :
    (monodromy u v).charpoly = (X^2 - 3*X + 1)^2 ∧
    IsUnit (monodromy u v) ∧ IsUnit (monodromy u v - 1) := by
  rw [Matrix.charpoly, isUnit_iff_isUnit_det, isUnit_iff_isUnit_det]
  have h : (monodromy u v).det = 1 := by
    rw [block _ rfl rfl rfl rfl]
    norm_num [monodromy,columns]
  have d : (monodromy u v - 1).det = 1 := by
    rw [block] <;> norm_num [monodromy,columns,Matrix.one_apply]
  refine ⟨?_,h.symm ▸ isUnit_one, d.symm ▸ isUnit_one⟩
  rw [block] <;> norm_num [charmatrix_apply,Matrix.diagonal_apply,monodromy,columns]
  ring

end ProductRigidity.Torus
