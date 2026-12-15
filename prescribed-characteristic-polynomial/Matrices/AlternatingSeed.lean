module

public import Matrices.AlternatingShell
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace Matrices
open Matrix Submodule Module
noncomputable section

abbrev AltSeed (b : ℕ) := Fin 6 → Fin 4 → Fin b
abbrev AltRectangle := Matrix (Fin 6) (Fin 4) ℤ

def altSeedMatrix {b : ℕ} (u : AltSeed b) : AltRectangle :=
  Matrix.of fun i j => 2 * ((u i j).val : ℤ) + if i.val = j.val then 1 else 0

theorem altSeedMatrix_inj {b : ℕ} : Function.Injective (altSeedMatrix (b := b)) := by
  intro u v he
  funext i j
  have hh := congrArg (fun M => M i j) he
  simp only [altSeedMatrix,Matrix.of_apply,add_left_inj] at hh
  exact Fin.ext (by omega)

theorem altSeedMatrix_bound {b : ℕ} (u : AltSeed b) (i j) :
    |(altSeedMatrix u i j : ℝ)| ≤ 2*b := by
  have h : (u i j).val+1 ≤ b := (u i j).isLt
  have hr : ((u i j).val : ℝ)+1 ≤ b := by exact_mod_cast h
  simp only [altSeedMatrix,Matrix.of_apply,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
  split <;> norm_num
  rw [abs_of_nonneg (by positivity)]
  linarith

def altSymplectic : IntSquare 4 :=
  !![0,1,0,0;-1,0,0,0;0,0,0,1;0,0,-1,0]

theorem altSymplectic_det : altSymplectic.det = 1 := by
  rw [detFour_eq]
  norm_num [altSymplectic,detFour,detThree]

theorem altSymplectic_transpose : altSymplecticᵀ = -altSymplectic := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [altSymplectic]

def altSeedForm {b : ℕ} (u : AltSeed b) : IntSquare 6 :=
  altSeedMatrix u * altSymplectic * (altSeedMatrix u)ᵀ

theorem altSeedForm_alt {b : ℕ} (u : AltSeed b) : AlternatingMatrix (altSeedForm u) := by
  have he : (altSeedForm u)ᵀ = -(altSeedForm u) := by
    rw [altSeedForm,transpose_mul,transpose_mul,transpose_transpose,altSymplectic_transpose,
      Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
  intro i j
  exact congrArg (fun M => M j i) he

def altTop (i : Fin 4) : Fin 6 := Fin.castLE (by decide : 4 ≤ 6) i

theorem altSeedMatrix_minor {b : ℕ} (u : AltSeed b) :
    ((altSeedMatrix u).submatrix altTop id).det ≠ 0 := by
  let f := Int.castRingHom (ZMod 2)
  have he : f.mapMatrix ((altSeedMatrix u).submatrix altTop id) = 1 := by
    ext i j
    change f (2 * ((u (altTop i) j).val : ℤ) + if i.val = j.val then 1 else 0) = _
    have ht : f 2 = 0 := by decide
    rw [map_add,map_mul,ht,zero_mul,zero_add,Matrix.one_apply]
    by_cases h : i = j
    · simp [h]
    · simp [h,show i.val ≠ j.val from fun he => h (Fin.ext he)]
  intro h
  have hh := congrArg f h
  rw [RingHom.map_det,he,det_one,map_zero] at hh
  exact one_ne_zero hh

theorem altSeedForm_minor {b : ℕ} (u : AltSeed b) :
    ((altSeedForm u).submatrix altTop altTop).det ≠ 0 := by
  let V := (altSeedMatrix u).submatrix altTop id
  have he : (altSeedForm u).submatrix altTop altTop = V * altSymplectic * Vᵀ := by
    ext i j
    simp [V,altSeedForm,Matrix.mul_apply]
  rw [he,det_mul,det_mul,det_transpose,altSymplectic_det,mul_one]
  exact mul_ne_zero (altSeedMatrix_minor u) (altSeedMatrix_minor u)

end
end Matrices
