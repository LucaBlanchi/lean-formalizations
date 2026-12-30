module

public import Proofs.PaleyDeform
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

def sizes (i : Fin 3) : ℂ := if i=0 then 2 else 20
def incidence : Matrix J (Fin 3) ℂ := of fun i j => if part i=j then 1 else 0
def palette (z : ℂ) : Mat (Fin 3) := of fun i j => shade z i j ^ 2
def entrySquare (Q : Mat ι) : Mat ι := of fun i j => Q i j ^ 2

theorem χ_energy : ∑ i, χ i^2 = 40 := by
  rw [←add_sum_erase _ _ (mem_univ 0),χ_zero,zero_pow (by decide : (2:ℕ)≠0),zero_add,
    sum_congr rfl fun i hi => χ_sq (mem_erase.mp hi).1,sum_const,nsmul_eq_mul,
    card_erase_of_mem (mem_univ _),card_univ,field_card]
  norm_num

theorem indicate_one (i : K) :
    (if part (some i)=1 then (1:ℂ) else 0) = (χ i^2+χ i)/2 := by
  by_cases h : i=0
  · simp [part,h,χ_zero]
  rcases χ_dichotomy h with he|he <;> norm_num [part,h,he]

theorem indicate_two (i : K) :
    (if part (some i)=2 then (1:ℂ) else 0) = (χ i^2-χ i)/2 := by
  by_cases h : i=0
  · simp [part,h,χ_zero]
  rcases χ_dichotomy h with he|he <;> norm_num [part,h,he]

theorem size_sum (i : Fin 3) :
    ∑ j : J, (if part j=i then (1:ℂ) else 0) = sizes i := by
  rw [Fintype.sum_option]
  fin_cases i
  · change 1 + (∑ j, if part (some j)=0 then (1:ℂ) else 0) = 2
    simp [part_zero];norm_num
  · change 0 + (∑ j, if part (some j)=1 then (1:ℂ) else 0) = 20
    simp_rw [indicate_one,←Finset.sum_div,sum_add_distrib,χ_sum,χ_energy]
    norm_num
  change 0 + (∑ j, if part (some j)=2 then (1:ℂ) else 0) = 20
  simp_rw [indicate_two,←Finset.sum_div,sum_sub_distrib,χ_sum,χ_energy]
  norm_num

theorem incidence_product : incidenceᴴ*incidence=diagonal sizes := by
  ext i j
  rw [Matrix.mul_apply,diagonal_apply]
  by_cases h : i=j
  · subst j
    rw [ite_eq_left rfl,←size_sum]
    exact sum_congr rfl fun x _ => by by_cases h : part x=i <;> simp [incidence,h]
  rw [ite_eq_right h]
  refine sum_eq_zero fun x _ => ?_
  by_cases he : part x=i <;> simp [incidence,he,h]

theorem entry_reduced (hz : ‖z‖=1) :
    entrySquare (rotated z) + 1 = incidence * palette z * incidenceᴴ := by
  have he (i j : J) : (incidence * palette z * incidenceᴴ) i j = (shade z (part i) (part j))^2 := by
    simp [Matrix.mul_apply,incidence,palette]
  ext i j
  rw [he,Matrix.add_apply,entrySquare,of_apply,deformed hz]
  by_cases h : i=j
  · subst j
    rw [H_diag,mul_zero,one_apply_eq]
    generalize part i=k
    fin_cases k <;> simp [shade]
  rw [one_apply_ne h,add_zero,mul_pow]
  rcases H_sign h with hh|hh <;> simp [hh]


end Paley

end ManovaMoments
