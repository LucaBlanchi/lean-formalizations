module

public import Proofs.RampReadout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single tick suffices for an all-delay word. It also provides a
bounded protocol when the available slack is too small for a smooth ramp. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Clock
open Finset Layers
open scoped Classical
variable {X A : Type} {enc : X → Cube A} {F d : Vec X} {q n : ℕ}

def impulse : Signal := fun i => if i=0 then 1 else 0

theorem read_tick [Fintype X] (D : Clock (codes enc n)) (k : ℕ) :
    Transition enc n k (fun w => D.output w impulse k) := by
  let i : Fin (k+1) := ⟨k,by omega⟩
  let b : Vec (Fin (k+1)) := fun j => if j=i then 1 else 0
  have he (v : Vec (Fin (k+1))) : dot b v = v i := by simp [dot,b,ite_mul]
  have hs : (1:ℝ)*1*power (k+1) impulse = 1 := by simp [power,impulse,ite_pow]
  have ht := transition D hs b (by rw [he];simp [b])
  simp only [one_mul,he,Nat.add_sub_cancel] at ht
  exact ht

namespace Timed
variable (C : Timed enc F d)

theorem exact_chain (hf : ∀ x,F x*F x=1) (hq : 0 < q) (hb : ∀ x,d x ≤ q) (w : Word X n)
    (hp : (∑ i,C.price q (w i)) < 1) (s : Signal) (r : ℕ) :
    (C.chain n).output w s (q*n+r) = (∏ i,F (w i)) * s r := by
  induction n generalizing s r with
  | zero =>
    simp only [Fintype.prod_empty,one_mul,mul_zero,zero_add]
    rfl
  | succ n ih =>
    rw [Fin.sum_univ_succ] at hp
    have hh : (∑ i : Fin n,C.price q (w i.succ)) < 1 := by linarith [C.price_nonneg q (w 0)]
    have hz : F (w 0) * C.cheap (w 0) q = 0 := by
      by_contra hn
      have h : 0 ≤ ∑ i : Fin n,C.price q (w i.succ) := sum_nonneg fun _ _ => C.price_nonneg _ _
      rw [show C.price q (w 0) = 1+C.costAt (w 0) by simp [price,hn]] at hp
      linarith [C.costAt_nonneg (w 0)]
    obtain ⟨_,he⟩ := C.cheap_zero _ (hf _) (hb _) hq hz
    rw [chain_step,Nat.mul_succ,add_assoc,ih (tail w) hh,he,ite_eq_left (by omega),
      Nat.add_sub_cancel_left,Fin.prod_univ_succ]
    unfold tail;ring

theorem impulse_protocol [Fintype X] (hf : ∀ x,F x*F x=1)
    (hq : 0 < q) (hb : ∀ x,d x ≤ q) (n : ℕ) :
    ∃ f,Transition enc n (q*n) f ∧
      ∀ w,1-2*(∑ i,C.price q (w i)) ≤ (∏ i,F (w i)) * f w := by
  refine ⟨_,read_tick (C.chain n) (q*n),fun w => ?_⟩
  by_cases h : (∑ i,C.price q (w i)) < 1
  · rw [← Nat.add_zero (q*n),C.exact_chain hf hq hb w h,show impulse 0=1 by simp [impulse],mul_one,sign_product hf w]
    linarith [show 0 ≤ ∑ i,C.price q (w i) from sum_nonneg fun _ _ => C.price_nonneg _ _]
  have he := (read_tick (C.chain n) (q*n)).bounded w
  have e : |(∏ i,F (w i)) * (C.chain n).output w impulse (q*n)| ≤ 1 := by
    rw [abs_mul,abs_of_sign (sign_product hf w),one_mul];exact he
  linarith [(abs_le.mp e).1]

end Timed
end DirectProduct.Clock
