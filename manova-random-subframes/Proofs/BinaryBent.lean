module

public import Proofs.BinaryXor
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


theorem hyperplane (i : Fin (2*m+1)) (b : Bool) :
    (∑ z : Cube (2*m+1), if z i=b then (1:ℂ) else 0) = (2^m:ℂ)^2 := by
  let f (z : Cube (2*m+1)) := if z i=b then (1:ℂ) else 0
  have he : ∑ z, f z + ∑ z, f (flipBit i z) = ∑ _ : Cube (2*m+1), (1:ℂ) := by
    rw [←sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    cases h : z i <;> cases b <;> simp [f,h]
  rw [show ∑ z, f (flipBit i z) = ∑ z, f z from Equiv.sum_comp (invol i).toPerm f] at he
  rw [sum_const,card_univ,cube_card,nsmul_eq_mul,mul_one,Nat.cast_pow,Nat.cast_ofNat,
    pow_succ,show (2:ℂ)^(2*m)=(2^m:ℂ)^2 by rw [mul_comm 2 m,pow_mul]] at he
  change ∑ z, f z = _
  linear_combination he/2

structure Bent (i : Fin n) (b : Bool) (f : Cube n → ℂ) : Prop where
  sq : ∀ z, f z ^2 = if z i=b then 1 else 0
  flip : ∀ j ≠ i, ∃ c : ℂ, c^2=1 ∧ ∀ z,
    f (flipBit j z) = c * parity z * sign (z j) * f z

theorem Bent.cancel {i : Fin (2*m+1)} {b : Bool} {f : Cube (2*m+1) → ℂ}
    (h : Bent i b f) (y) (hy : y≠empty _) : ∑ z, f z * f (addBits z y) = 0 := by
  by_cases hi : y i=false
  · obtain ⟨j,hj,hpar⟩ := witness i y hy hi
    obtain ⟨c,hc,hflip⟩ := h.flip j hj
    refine cancel_sum j _ fun z => ?_
    rw [add_flip,hflip,hflip,parity_add,show sign (addBits z y j) =
      sign (z j) * sign (y j) from sign_add _ _]
    calc
      _ = c^2 * (parity z)^2 * sign (z j)^2 * (parity y * sign (y j)) *
          (f z * f (addBits z y)) := by ring
      _ = _ := by simp [hc,hpar]
  refine sum_eq_zero fun z _ => ?_
  have hz (u : Cube (2*m+1)) (hu : u i ≠ b) : f u = 0 := by
    simpa [hu] using h.sq u
  by_cases hh : z i=b
  · rw [hz (addBits z y) (by cases b <;> simp_all [addBits]),mul_zero]
  rw [hz z hh,zero_mul]

theorem Bent.dense {i : Fin (2*m+1)} {b : Bool} {f : Cube (2*m+1) → ℂ}
    (h : Bent i b f) : (∑ z, f z) = 2^m ∨ (∑ z, f z) = -(2^m) := by
  rw [←sq_eq_sq_iff_eq_or_eq_neg,square_sum,sum_eq_single (empty _)]
  · simp only [add_empty,←pow_two,h.sq]; exact hyperplane i b
  · exact fun y _ hy => h.cancel y hy
  simp


end Binary

end ManovaMoments
