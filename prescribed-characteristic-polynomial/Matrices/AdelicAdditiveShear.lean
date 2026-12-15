module

public import Matrices.AdelicAdditiveLocal
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Matrices
open Matrix
noncomputable section

variable {R : Type*} [CommRing R] {n : ℕ}

theorem additiveShear_flip (i j : Fin n) (hij : i ≠ j) (c : R) :
    let d := additiveDiag (fun a : Fin n => if a = i then (-1 : Rˣ) else 1)
    d * additiveShear i j hij c = additiveShear i j hij (-c) * d := by
  intro d
  apply Units.ext
  change d.val * transvection i j c = transvection i j (-c) * d.val
  simp only [d,additiveDiag]
  ext a b
  rw [diagonal_mul,mul_diagonal]
  simp [transvection,Matrix.one_apply,single_apply]
  split_ifs <;> simp <;> grind

theorem additiveShear_character (F : GL (Fin n) R →* ℝ)
    (hF : ∀ g, 0 < F g) (i j : Fin n) (hij : i ≠ j) (c : R) :
    F (additiveShear i j hij c) = 1 := by
  let d := additiveDiag (fun a : Fin n => if a = i then (-1 : Rˣ) else 1)
  have he : F (additiveShear i j hij c) = F (additiveShear i j hij (-c)) := by
    apply mul_left_cancel₀ (hF d).ne'
    rw [← map_mul,show d * _ = _ from additiveShear_flip i j hij c,map_mul,mul_comm]
  have hi : additiveShear i j hij c * additiveShear i j hij (-c) = 1 := by
    apply Units.ext
    exact (additiveShear i j hij c).val_inv
  have hh := congrArg F hi
  rw [map_mul,map_one,← he] at hh
  nlinarith [hF (additiveShear i j hij c)]

end
end Matrices
