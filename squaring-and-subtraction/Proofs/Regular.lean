module

public import Proofs.Batch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Families of integer registers with a uniform linear simulation bound. -/
@[expose] public section
noncomputable section
namespace AMC.Simulation
open Finset
open scoped Classical

variable {I : Type} {r M u v : I → ℕ} {x y w : I → ℤ} {R : Subring (I → ℤ)}


structure Regular (r M : I → ℕ) (R : Subring (I → ℤ)) : Prop where
  large : ∀ i, 2 ≤ M i
  base : lift M ∈ R
  masks : ∀ z, (∀ i,(z i : ℤ).natAbs ≤ 1) → z ∈ R
  size : ∀ z ∈ R, ∃ d : ℕ, ∀ i, mag z i ≤ M i ^ d
  cost : Bank r R

theorem Regular.select (h : Regular r M R) (hx : x∈R) (hy : y∈R)
    {w : I → ℤ} (e : ∀ i,w i=x i ∨ w i=y i) : w ∈ R := by
  let z : I → ℤ := fun i => if w i=x i then 1 else 0
  have hz : z ∈ R := h.masks _ (by intro i;unfold z;split <;> decide)
  have he : w = z*x + (1-z)*y := by
    ext i
    by_cases h : w i=x i
    · simp [z,h]
    simp [z,h];exact (e i).resolve_left h
  rw [he];exact R.add_mem (R.mul_mem hz hx) (R.mul_mem (R.sub_mem R.one_mem hz) hy)

theorem Regular.abs (h : Regular r M R) (hx : x ∈ R) : lift (mag x) ∈ R := by
  apply h.select hx (R.neg_mem hx)
  intro i;simp [lift,mag];omega

theorem Regular.power (h : Regular r M R) (k : ℕ) : lift (fun i => M i^k) ∈ R := by
  rw [show lift (fun i => M i^k) = lift M ^ k by ext;simp [lift]]
  exact R.pow_mem h.base _

end AMC.Simulation
