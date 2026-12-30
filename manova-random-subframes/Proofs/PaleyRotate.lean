module

public import Proofs.PaleyBase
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

def exchange := Equiv.swap (none:J) (some 0)
def switch : Mat J := of fun i j => if exchange i=j then 1 else 0
def turn (z : ℂ) := ((1+z)/2) • (1:Mat J) + ((1-z)/2) • switch
def rotated (z : ℂ) := turn z*H*(turn z)ᴴ

theorem swap_twice (i : J) : exchange (exchange i) = i := Equiv.swap_apply_self ..

theorem swap_iff (i j : J) : exchange i=j ↔ exchange j=i := by
  constructor <;> rintro rfl <;> rw [swap_twice]

theorem switch_left (A : Mat J) (i j : J) :
    (switch*A) i j = A (exchange i) j := by simp [switch,Matrix.mul_apply]

theorem switch_right (A : Mat J) (i j : J) :
    (A*switch) i j = A i (exchange j) := by
  simp only [switch,Matrix.mul_apply,of_apply,swap_iff _ j]
  simp

theorem switch_star : switchᴴ=switch := by
  ext i j
  simp [switch,swap_iff]

theorem switch_pair : switch*switch=1 := by
  ext i j
  rw [switch_left,switch,of_apply,swap_twice,Matrix.one_apply]

theorem turn_star (z : ℂ) : (turn z)ᴴ=turn (conj z) := by
  simp [turn,conjTranspose_smul,switch_star]

theorem turn_unit (hz : ‖z‖=1) : turn z*(turn z)ᴴ=1 := by
  have hh : z*conj z = 1 := by rw [Complex.mul_conj,←Complex.sq_norm,hz];simp
  rw [turn_star,turn,turn,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,switch_pair,smul_smul]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  linear_combination ((1:Mat J) i j/2-switch i j/2)*hh

theorem rotated_apply (z : ℂ) (i j : J) :
    rotated z i j =
      (1+conj z)/2*((1+z)/2 * H i j + (1-z)/2 * H (exchange i) j) +
      (1-conj z)/2*((1+z)/2 * H i (exchange j) + (1-z)/2 * H (exchange i) (exchange j)) := by
  rw [rotated,turn_star,turn,turn,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,switch_right]
  simp only [Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,switch_left]

theorem rotated_star (z : ℂ) : (rotated z)ᴴ=rotated z := by
  simp [rotated,H_hermitian,Matrix.mul_assoc]

theorem rotated_sq (hz : ‖z‖=1) : rotated z * rotated z = ((Fintype.card J:ℂ)-1) • (1:Mat J) := by
  have hh := turn_unit hz
  have he := mul_eq_one_comm.mp hh
  rw [rotated,←Matrix.mul_assoc,←Matrix.mul_assoc,Matrix.mul_assoc _ (turn z)ᴴ,he,Matrix.mul_one,
    Matrix.mul_assoc _ H H,H_good.sq,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hh]

end Paley

end ManovaMoments
