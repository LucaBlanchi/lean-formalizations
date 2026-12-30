module

public import Proofs.PaleyRotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Paley
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {s t x y ρ a δ R : ℝ} {z : ℂ} {Q : Mat ι}

def part (i : J) : Fin 3 :=
  match i with
  | none => 0
  | some x => if x=0 then 0 else if χ x=1 then 1 else 2

def shade (z : ℂ) (i j : Fin 3) : ℂ :=
  if i=0 ∧ j=2 then z else if i=2 ∧ j=0 then conj z else 1

theorem shade_flip (z : ℂ) (i j : Fin 3) :
    conj (shade z i j) = shade z j i := by
  fin_cases i <;> fin_cases j <;> simp [shade]

theorem shade_norm (hz : ‖z‖=1) (i j : Fin 3) : ‖shade z i j‖=1 := by
  simp only [shade];split_ifs <;> simp [hz]

theorem part_zero (i : J) : part i=0 ↔ i=none ∨ i=some 0 := by
  cases i with
  | none => simp [part]
  | some i => by_cases h : i=0 <;> simp [part,h];split <;> decide

theorem external_eq {i : J} (hi : part i≠0) : exchange i=i := by
  have hh := (part_zero i).not.mp hi
  exact Equiv.swap_apply_of_ne_of_ne (fun h => hh (Or.inl h)) (fun h => hh (Or.inr h))

theorem diagonal_pair (hz : ‖z‖=1) {i j : J} (hi : part i=0) (hj : part j=0) :
    rotated z i j = shade z (part i) (part j) * H i j := by
  have hh : z*conj z = 1 := by rw [Complex.mul_conj,←Complex.sq_norm,hz];simp
  rw [hi,hj,rotated_apply]
  rcases (part_zero _).mp hi with rfl|rfl <;> rcases (part_zero _).mp hj with rfl|rfl <;>
    simp [exchange,H,χ_zero,shade] <;> solve | linear_combination hh/2 | linear_combination -hh/2

theorem across (z : ℂ) {i j : J} (hi : part i=0) (hj : part j≠0) :
    rotated z i j = shade z (part i) (part j) * H i j := by
  rw [hi,rotated_apply,external_eq hj]
  cases j with
  | none => exact (hj rfl).elim
  | some k =>
    have hk : k ≠ 0 := fun h => hj ((part_zero _).mpr (Or.inr (by rw [h])))
    rcases (part_zero _).mp hi with rfl|rfl <;> rcases χ_dichotomy hk with hz|hz <;>
      norm_num [exchange,H,part,shade,hk,hz] <;> ring

theorem deformed (hz : ‖z‖=1) (i j : J) :
    rotated z i j = shade z (part i) (part j) * H i j := by
  by_cases hi : part i=0
  · by_cases hj : part j=0
    · exact diagonal_pair hz hi hj
    exact across z hi hj
  by_cases hj : part j=0
  · nth_rw 1 [←rotated_star z]
    rw [conjTranspose_apply,Complex.star_def,across z hj hi,map_mul,shade_flip,H_real,H_symm]
  rw [rotated_apply,external_eq hi,external_eq hj]
  simp [shade,hi,hj]
  ring

theorem conference (hz : ‖z‖=1) : Conference (rotated z) := by
  refine ⟨⟨rotated_star _,fun i => ?_,fun i j h => ?_⟩,rotated_sq hz⟩
  · rw [deformed hz,H_diag,mul_zero]
  rw [deformed hz,norm_mul,shade_norm hz,H_good.unimod _ _ h,one_mul]


end Paley

end ManovaMoments
