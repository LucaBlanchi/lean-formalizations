module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace Matrices.LocalOrder
open Finset

/-- Average a uniform lower bound over translations without assuming that
the parameter space acts freely, or even that it is a group. -/
theorem translate_lower {Ω Y : Type} [Fintype Y] [Nonempty Y]
    (s : Finset Ω) (g : Ω → Prop) [DecidablePred g]
    (shift : Y → Ω → Ω) (hi : ∀ y,Function.Injective (shift y))
    (hs : ∀ y,∀ x ∈ s,shift y x ∈ s) {C : ℕ}
    (h : ∀ x ∈ s,Fintype.card Y ≤ C * (univ.filter fun y => g (shift y x)).card) :
    s.card ≤ C * (s.filter g).card := by
  classical
  have hh (y : Y) : (s.filter (fun x => g (shift y x))).card ≤ (s.filter g).card :=
    card_le_card_of_injOn (shift y) (fun x hx =>
      mem_filter.mpr ⟨hs y x (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩) (hi y).injOn
  have he : ∑ x ∈ s,(univ.filter fun y => g (shift y x)).card =
      ∑ y,(s.filter (fun x => g (shift y x))).card := by
    simpa only [sum_boole,Nat.cast_id] using sum_comm (s := s) (t := (univ : Finset Y))
      (f := fun x y => if g (shift y x) then (1:ℕ) else 0)
  have ht := sum_le_sum h
  rw [← mul_sum,he,sum_const,nsmul_eq_mul,Nat.cast_id] at ht
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Y))
  refine ht.trans ((Nat.mul_le_mul_left C (sum_le_sum (fun y _ => hh y))).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_comm (Fintype.card Y),mul_assoc]

theorem weighted_double_count {Ω I : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (s : Finset I) (w : I → ℕ) (g : Ω → Prop) [DecidablePred g]
    (t : I → Finset Ω) {C B : ℕ} (ht : ∀ i ∈ s,Fintype.card Ω = w i * (t i).card)
    (hl : ∀ i ∈ s,(t i).card ≤ C * ((t i).filter g).card)
    (hu : ∀ x,g x → ∑ i ∈ s, (if x ∈ t i then w i else 0) ≤ B)
    :
    s.card ≤ C*B := by
  classical
  have hd (x : Ω) : ∑ i ∈ s,(if x ∈ (t i).filter g then w i else 0) ≤ B := by
    by_cases h : g x
    · simpa only [mem_filter,h,and_true] using hu x h
    · simp [h]
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Ω))
  calc
    _ = ∑ _i ∈ s,Fintype.card Ω := by simp
    _ ≤ ∑ i ∈ s,C * ∑ x : Ω,(if x ∈ (t i).filter g then w i else 0) := by
      refine sum_le_sum fun i hi => ?_
      rw [ht i hi,← sum_filter]
      simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,Nat.cast_id]
      exact (Nat.mul_le_mul_left (w i) (hl i hi)).trans_eq (by ring)
    _ ≤ C * ∑ _x : Ω,B := by rw [← mul_sum,sum_comm]; exact Nat.mul_le_mul_left _ (sum_le_sum fun x _ => hd x)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_comm (Fintype.card Ω),mul_assoc]

end Matrices.LocalOrder
