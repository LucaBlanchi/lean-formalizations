module

public import Proofs.Horner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Single-digit borrow in a variable radix, including short power runs. -/
@[expose] public section
noncomputable section
namespace AMC.Simulation
open Finset
open scoped Classical

variable {I : Type} {r M u v : I → ℕ} {x y w : I → ℤ} {R : Subring (I → ℤ)}


theorem capped (hr : Regular r M R) (u : I → ℕ) (d : ℕ) :
    lift (fun i => M i^(2^min (u i) d)) ∈ R := by
  induction d with
  | zero => simpa using hr.base
  | succ d ih =>
    apply hr.select ih (hr.power (2^(d+1)))
    intro i
    by_cases h : u i ≤ d
    · left;simp [lift,min_eq_left h,min_eq_left (show u i ≤ d+1 by omega)]
    right;simp [lift,min_eq_right (show d+1 ≤ u i by omega)]

theorem large_enough (hr : Regular r M R) (hx : x∈R) :
    ∃ d : ℕ, ∀ i, mag x i ≤ M i^(2^d) := by
  obtain ⟨d,h⟩ := hr.size _ hx
  exact ⟨d,fun i => (h i).trans (Nat.pow_le_pow_right (by have := hr.large i;omega)
    (Nat.lt_two_pow_self (n:=d)).le)⟩

theorem nat_digit (a b : ℤ) (u v : ℕ) (ha : a.natAbs ≤ v) (hu : v ≤ u) :
    (a+↑u*b).natAbs = a.natAbs+u*b.natAbs ∨
    (a+↑u*b).natAbs = (u-v)+(v-a.natAbs)+u*(b.natAbs-1) := by
  rcases le_or_gt 0 a with ha'|ha' <;> rcases le_or_gt 0 b with hb'|hb'
  · left;rw [Int.natAbs_add_of_nonneg ha' (by positivity),Int.natAbs_mul,Int.natAbs_natCast]
  · right
    have hh : (↑(u * b.natAbs) : ℤ) = -↑u*b := by
      rw [Nat.cast_mul,show (↑b.natAbs:ℤ) = -b by omega];ring
    have hc : u ≤ u*b.natAbs := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.mul_sub,Nat.mul_one];rw [neg_mul] at hh
    omega
  by_cases e : b=0
  · left;simp [e]
  right
  have hh : (↑(u * b.natAbs) : ℤ) = ↑u*b := by rw [Nat.cast_mul,show (↑b.natAbs:ℤ) = b by omega]
  have hc : u ≤ u*b.natAbs := Nat.le_mul_of_pos_right _ (by omega)
  rw [Nat.mul_sub,Nat.mul_one];omega
  left
  have hh : (↑(u * b.natAbs) : ℤ) = -(↑u*b) := by
    rw [Nat.cast_mul,show (↑b.natAbs:ℤ) = -b by omega];ring
  omega

theorem partial_minus (hy : ∀ a ∈ R, Ready R M u (mag (y+a))) :
    Ready R M u (fun i => mag y i-1) := by
  have he := hy _ R.one_mem
  have hf := hy _ (R.neg_mem R.one_mem)
  have hz : Ready R M u (fun _ => 0) := Ready.zero
  have h : Ready R M u (fun i => if y i < 0 then mag (y+1) i else mag (y + -1) i) :=
    he.either hf (by intro i;split <;> simp)
  apply h.either hz
  intro i;split <;> simp [mag] <;> omega

end AMC.Simulation
