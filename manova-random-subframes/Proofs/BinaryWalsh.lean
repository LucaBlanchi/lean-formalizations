module

public import Proofs.BinarySigns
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


def chi (x y : Cube n) := ∏ j, if x j then sign (y j) else 1

@[simp] theorem chi_sq (x y : Cube n) : chi x y ^2 = 1 := by
  simp [chi,←prod_pow,ite_pow]

@[simp] theorem chi_star (x y : Cube n) : star (chi x y) = chi x y := by
  simp [chi,star_prod,apply_ite star]

theorem chi_comm (x y : Cube n) : chi x y = chi y x := by
  refine prod_congr rfl fun i _ => ?_
  cases hx : x i <;> cases hy : y i <;> simp [sign]

theorem toggle_chi (i : Fin n) (x y : Cube n) :
    chi x (flipBit i y) = sign (x i) * chi x y := by
  have he : sign (x i) = ∏ j, if j=i then sign (x j) else 1 := by simp
  unfold chi
  rw [he,←prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases h : j=i
  · subst j; cases hx : x i <;> cases hy : y i <;> simp [sign,hy]
  rw [flip_ne _ (Ne.symm h),ite_eq_right h,one_mul]

theorem cancel_sum (i : Fin n) (f : Cube n → ℂ) (h : ∀ x, f (flipBit i x) = -f x) :
    ∑ x, f x = 0 := by
  have he : ∑ x, -f x = ∑ x, f x :=
    Fintype.sum_equiv (invol i).toPerm _ _ fun x => (h x).symm
  rw [sum_neg_distrib] at he
  linear_combination -he/2

theorem cube_card (n : ℕ) : Fintype.card (Cube n) = 2^n := by
  simp [Cube,Bits]

def H (n : ℕ) : Mat (Cube n) := of chi

@[simp] theorem H_apply (x y : Cube n) : H n x y = chi x y := rfl

theorem H_mul (n : ℕ) : H n * (H n)ᴴ = (2^n:ℂ) • 1 := by
  ext x y
  simp only [Matrix.mul_apply,conjTranspose_apply,H_apply,chi_star,Matrix.smul_apply,
    smul_eq_mul,one_apply]
  by_cases h : x=y
  · subst y
    simp [←pow_two]
  rw [ite_eq_right h,mul_zero]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine cancel_sum i _ fun z => ?_
  rw [toggle_chi,toggle_chi]
  cases hx : x i <;> cases hy : y i <;> simp_all [sign]


end Binary

end ManovaMoments
