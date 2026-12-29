module

public import Proofs.Three

@[expose] public section

open scoped Simplicial
open Finset

namespace JSJLocal

variable {X : SSet} {p : ℕ} [Fact p.Prime]

def red (p : ℕ) {n : ℕ} (a : X _⦋n⦌ → ℤ) := fun x => (a x : ZMod p)

theorem closed_torsion {a : X _⦋2⦌ → ℤ}
    (h : ∃ t : X _⦋1⦌ → ℤ, ∀ b, δ ℤ t b = p * a b) :
    Closed (ZMod p) (red p a) := by
  obtain ⟨t, ht⟩ := h
  have hh : Closed ℤ a := by
    intro x
    apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    rw [mul_zero, mul_sum]
    refine Eq.trans ?_ (δ_closed ℤ t x)
    apply sum_congr rfl
    intro i _
    rw [ht, smul_eq_mul, smul_eq_mul, mul_left_comm]
  intro x
  have H := congrArg (Int.cast (R := ZMod p)) (hh x)
  simpa only [smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_zero, red] using H

theorem adjust_closed {a : X _⦋2⦌ → ZMod p} (ha : Closed (ZMod p) a)
    (u : X _⦋1⦌ → ZMod p) :
    Closed (ZMod p) (fun x => a x - δ (ZMod p) u x) := by
  intro x
  simp only [smul_sub, sum_sub_distrib, ha x, δ_closed (ZMod p) u x, sub_zero]

theorem binary {a : X _⦋2⦌ → ℤ}
    (h : ∃ t : X _⦋1⦌ → ℤ, ∀ b, δ ℤ t b = p * a b) :
    ∃ u v : X _⦋1⦌ → ZMod p, ∀ b, red p a b - δ (ZMod p) u b = 0 ∨
      red p a b - δ (ZMod p) v b = 0 := by
  obtain ⟨t, ht⟩ := h
  let d : X _⦋1⦌ → ℤ := fun e => t e / (p : ℤ)
  refine ⟨red p d, fun e => red p d e + 1, ?_⟩
  intro b
  have e := ht b
  rw [delta_edge] at e
  have hs : a b - δ ℤ d b = 0 ∨ a b - δ ℤ d b = 1 := by
    rw [delta_edge]
    exact rounding _ _ _ _ _ (by exact_mod_cast (Fact.out : p.Prime).pos) e.symm
  have he : red p a b - δ (ZMod p) (red p d) b = ((a b - δ ℤ d b : ℤ) : ZMod p) := by
    simp [red, delta_edge]
  rw [he]
  rcases hs with h0 | h1
  · left; simp [h0]
  · right
    rw [h1, Int.cast_one, delta_edge] at he
    rw [delta_edge]
    rw [← sub_self (1 : ZMod p)]
    nth_rw 1 [← he]
    ring

end JSJLocal
