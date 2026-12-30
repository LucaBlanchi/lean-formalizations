module

public import Proofs.Above
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At the exact optimum the delays may differ. The step response before a
given integer time is a short sign polynomial. Equality forces a pure delay. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Clock
open Finset Layers
open scoped Classical
variable {X A : Type} {enc : X → Cube A} {F d : Vec X} {q : ℕ}

theorem optimal [Fintype X] [Nonempty X] [Fintype A]
    (hi : Function.Injective enc) (hf : ∀ x,F x*F x=1) :
    ∃ d : Vec X, (∀ x,0 ≤ d x) ∧ (∀ x,d x ≤ signedAdv enc F) ∧ Nonempty (Timed enc F d) := by
  obtain ⟨T⟩ := phase_witness hi hf
  let a := fun x => joinPort 1 (phaseMem T.j (enc x) (T.v x))
  let b := fun x => joinPort (F x) (T.v x)
  have eg : gram a = gram b := by
    funext x y
    simp only [gram,a,b,join_dot,one_mul,T.equation]
  obtain ⟨G,hG⟩ := align a b eg
  let S := fun x => atGate T.j G (enc x)
  have base (x) : (S x).act (1,T.v x) = (F x,T.v x) := congrArg separatePort (hG x)
  choose u hu he hc using fun x => (S x).reduce (base x)
  exact ⟨fun x => dot (u x) (u x),fun x => dot_nonneg _,
    fun x => (hc x).trans (T.cost x).le,⟨⟨fromGate enc T.j G,S,fun _ _ _ => rfl,
      fun x => Classical.choice ((S x).jets (he x) (hu x) rfl (hf x))⟩⟩⟩

theorem balance (C : Clock enc) (x : X) (s : Signal) (t : ℕ) :
    power t (C.output x s) + dot (C.mem x s t) (C.mem x s t) = power t s := by
  induction t with
  | zero => simp [power,mem]
  | succ t ih =>
    unfold power at *
    rw [sum_range_succ,sum_range_succ,←ih]
    have he := C.energy x x (s t) (s t) (C.mem x s t) (C.mem x s t)
    rw [step_actual,phaseMem_dot] at he
    dsimp only at he
    linarith

namespace Timed
variable (C : Timed enc F d) (x : X)

theorem base : C.step x 1 (C.jets x).v = (F x,(C.jets x).v) := by
  rw [C.realization,(C.jets x).base]

theorem delay_eq (hf : F x*F x=1) : dot (C.jets x).v (C.jets x).v = d x := by
  let J := C.jets x
  have h := (C.S x).preserve 1 0 J.v J.r
  rw [J.base,J.first] at h
  dsimp only at h
  rw [add_right] at h
  change dot J.v J.v = d x
  linear_combination h + d x * hf

def early (q : ℕ) := ∑ t ∈ range q,C.output x 1 t

theorem early_eq (q : ℕ) :
    F x * C.early x q + dot (C.jets x).v (C.mem x 1 q) = q := by
  unfold early
  induction q with
  | zero => simp [mem]
  | succ q ih =>
    have h := C.energy x x 1 ((1:Signal) q) (C.jets x).v (C.mem x 1 q)
    rw [C.base,step_actual,phaseMem_dot] at h
    dsimp only [Pi.one_apply] at h
    rw [sum_range_succ]
    push_cast
    linarith

theorem early_identity (hf : F x*F x=1) (q : ℕ) :
    2 * (F x * C.early x q) = (q:ℝ) - d x + power q (C.output x 1) +
      dot ((C.jets x).v-C.mem x 1 q) ((C.jets x).v-C.mem x 1 q) := by
  rw [dot_sub,sub_right,sub_right,dot_comm (C.mem _ _ _),C.delay_eq x hf]
  have h := C.balance x 1 q
  rw [show power q 1 = q by simp [power]] at h
  linarith only [C.early_eq x q,h]

theorem early_ge (hf : F x*F x=1) (q : ℕ) :
    (q:ℝ)-d x ≤ 2 * (F x * C.early x q) := by
  rw [C.early_identity x hf]
  exact (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)).trans
    (le_add_of_nonneg_right (dot_nonneg _))

theorem early_zero (hf : F x*F x=1) (hd : d x ≤ q) (he : C.early x q = 0) :
    d x = q ∧ ∀ t,C.output x 1 t = if q ≤ t then F x else 0 := by
  have h := C.early_identity x hf q
  have hp : 0 ≤ power q (C.output x 1) := sum_nonneg fun _ _ => sq_nonneg _
  have hn := dot_nonneg ((C.jets x).v-C.mem x 1 q)
  have hm : C.mem x 1 q = (C.jets x).v := by
    by_contra ht
    have hh := dot_pos _ (sub_ne_zero.mpr (Ne.symm ht))
    rw [he] at h
    linarith
  rw [he] at h
  refine ⟨by linarith,fun t => ?_⟩
  split
  next ht =>
    have hv : C.mem x 1 t = (C.jets x).v := by
      induction t,ht using Nat.le_induction with
      | base => exact hm
      | succ k _ ih => rw [mem,ih,Pi.one_apply,C.base]
    rw [output,hv,Pi.one_apply,C.base]
  next ht =>
    have hh : (C.output x 1 t)^2 ≤ power q (C.output x 1) :=
      single_le_sum (f:=fun i => (C.output x 1 i)^2) (fun _ _ => sq_nonneg _)
        (mem_range.mpr (lt_of_not_ge ht))
    nlinarith
end Timed
end DirectProduct.Clock
