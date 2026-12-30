module

public import Proofs.Expect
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


abbrev Cube (n : ℕ) := Bits (Fin n)

def sign (x : Bool) : ℂ := if x then -1 else 1

@[simp] theorem sign_not (x) : sign (!x) = -sign x := by cases x <;> simp [sign]
@[simp] theorem sign_sq (x) : sign x ^2 = 1 := by cases x <;> norm_num [sign]
@[simp] theorem sign_mul (x) : sign x * sign x = 1 := by rw [←pow_two,sign_sq]
@[simp] theorem sign_star (x) : star (sign x) = sign x := by cases x <;> simp [sign]
@[simp] theorem flip_at (x : Cube n) (i) : flipBit i x i = !(x i) := by simp [flipBit]
theorem flip_ne (x : Cube n) {i j} (h : i ≠ j) : flipBit i x j = x j := by
  simp [flipBit,h.symm]

def prefixSign (i : Fin n) (x : Cube n) := ∏ j, if j < i then sign (x j) else 1

@[simp] theorem prefixSign_star (i : Fin n) (x : Cube n) :
    star (prefixSign i x) = prefixSign i x := by
  simp [prefixSign,star_prod,apply_ite star]

@[simp] theorem prefixSign_sq (i : Fin n) (x : Cube n) :
    prefixSign i x ^ 2 = 1 := by
  simp [prefixSign,←prod_pow,ite_pow]

theorem toggle_prefix (i j : Fin n) (x : Cube n) :
    prefixSign i (flipBit j x) = (if j < i then -1 else 1) * prefixSign i x := by
  unfold prefixSign
  rw [←mul_prod_erase _ _ (mem_univ j),←mul_prod_erase univ
    (fun l => if l < i then sign (x l) else 1) (mem_univ j)]
  have he : ∏ l ∈ univ.erase j, (if l < i then sign (flipBit j x l) else 1) =
      ∏ l ∈ univ.erase j, (if l < i then sign (x l) else 1) :=
    prod_congr rfl fun l h => by rw [flip_ne _ (mem_erase.mp h).1.symm]
  rw [he,flip_at,sign_not]; split <;> ring

def quad (x : Cube n) := ∏ i, if x i then prefixSign i x else 1
def parity (x : Cube n) := ∏ j, sign (x j)

@[simp] theorem parity_sq (x : Cube n) : parity x ^2 = 1 := by
  simp [parity,←prod_pow]

@[simp] theorem quad_sq (x : Cube n) : quad x ^2 = 1 := by
  simp [quad,←prod_pow,ite_pow]

@[simp] theorem quad_star (x : Cube n) : star (quad x) = quad x := by
  simp [quad,star_prod,apply_ite star]

theorem suffix (j : Fin n) (x : Cube n) :
    (∏ i, if j < i then sign (x i) else 1) * prefixSign j x =
    parity x * sign (x j) := by
  have he : sign (x j) = ∏ i, if i=j then sign (x i) else 1 := by simp
  unfold parity prefixSign
  rw [he,←prod_mul_distrib,←prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rcases lt_trichotomy j i with h|h|h
  · simp [h,h.ne',h.not_gt]
  · subst i; simp
  · simp [h,h.ne,h.not_gt]

theorem toggle_quad (j : Fin n) (x : Cube n) :
    quad (flipBit j x) = parity x * sign (x j) * quad x := by
  have he : prefixSign j x = ∏ i, if i=j then prefixSign i x else 1 := by simp
  rw [←suffix,he]
  unfold quad
  rw [←prod_mul_distrib,←prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [toggle_prefix]
  by_cases h : i=j
  · subst i
    have hs := prefixSign_sq j x
    rw [pow_two] at hs
    cases hx : x j <;> simp [hx,hs]
  rw [flip_ne _ (Ne.symm h)]
  by_cases ht : j < i <;> cases hx : x i <;> simp [sign,h,ht]


end Binary

end ManovaMoments
