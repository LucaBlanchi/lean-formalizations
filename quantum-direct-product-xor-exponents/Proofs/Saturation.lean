module

public import Proofs.OptimalClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A signed witness attaining the optimum on the constant vector forces
the reduced clock delay to be constant. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Clock
open Finset Layers
open scoped Classical
variable {X A : Type} [Fintype X] {enc : X → Cube A} {F d : Vec X} {D ε : ℝ} {H : End X}

theorem saturated (C : Timed enc F d) (hf : ∀ x,F x*F x=1) (ha : admissible enc F H)
    (he : H 1 = D • (1:Vec X)) (hb : ∀ x,d x ≤ D) : d = fun _ => D := by
  let v (x) := (C.jets x).v
  let w (x) := phaseMem C.j (enc x) (v x)
  have eg : ray F + gram v = ray (1:Vec X) + gram w := by
    funext x y
    have hu := C.energy x y 1 1 (v x) (v y)
    unfold v at hu
    rw [C.base,C.base] at hu
    exact hu
  have eh := congrArg (evalForm H) eg
  have h₁ : H F = - (D • F) := by
    have he' := ha.2.1 1
    rw [he,map_smul,show Layers.diag F 1 = F by ext;simp [Layers.diag]] at he'
    exact he'
  have hu : dot (H F) F = - (D*Fintype.card X) := by
    rw [h₁,←neg_smul,dot_scale]
    simp [dot,hf]
  rw [map_add,map_add,evalRay,evalRay,he,dot_scale,hu,gram_eval,gram_eval] at eh
  have hm (i : C.Mem) : evalForm H (ray (fun x => v x i)) - evalForm H (ray (fun x => w x i)) ≤
      2 * dot (fun x => v x i) (fun x => v x i) := by
    rw [evalRay,evalRay]
    cases h : C.j i with
    | none =>
      have hw : (fun x => w x i) = (fun x => v x i) := by ext;simp [w,phaseMem,h,phase]
      rw [hw,sub_self];exact mul_nonneg (by norm_num) (dot_nonneg _)
    | some a =>
      have hw : (fun x => w x i) = toggle enc a (fun x => v x i) := by ext;simp [w,phaseMem,h,toggle]
      rw [hw];exact ha.2.2 a _
  have ht := sum_le_sum (s:=univ) (fun i _ => hm i)
  rw [sum_sub_distrib,←mul_sum] at ht
  have hv : (∑ i,dot (fun x => v x i) (fun x => v x i)) = ∑ x,d x := by
    unfold dot;rw [sum_comm]
    exact sum_congr rfl fun x _ => C.delay_eq x (hf x)
  rw [hv] at ht
  rw [show dot (1:Vec X) 1 = Fintype.card X by simp [dot]] at eh
  have hh : ∑ _ : X,D ≤ ∑ x,d x := by rw [sum_const,card_univ,nsmul_eq_mul];linarith
  funext x
  by_contra hn
  exact hh.not_gt (sum_lt_sum (fun y _ => hb y) ⟨x,mem_univ _,lt_of_le_of_ne (hb x) hn⟩)

theorem constant_device [Nonempty X] [Fintype A] (hi : Function.Injective enc) (hf : ∀ x,F x*F x=1)
    (ha : admissible enc F H) (he : H 1 = D • (1:Vec X)) (hD : signedAdv enc F = D) :
    Nonempty (Timed enc F (fun _ => D)) := by
  obtain ⟨d,_,hb,⟨C⟩⟩ := optimal hi hf
  rw [hD] at hb
  have h := saturated C hf ha he hb
  subst d
  exact ⟨C⟩

end DirectProduct.Clock

namespace DirectProduct.Layers
open Clock
variable {n h b : ℕ} {ε : ℝ}

theorem layer_device (hn : b+2*h=n) (hb : 0 < b) :
    Nonempty (Timed (code (n:=n) (h:=h)) target (fun _ => exponent b h)) := by
  let _ := layer_nonempty (h:=h) (n:=n) (by omega)
  obtain ⟨H,hs,_,hd⟩ := weighted (weight_coherent (n:=n) (h:=h) (b:=b))
  exact constant_device (unique_label (by omega)) target_sq (additive_witness hn hb hs hd)
    (hd _ _ (.low Face.start)) (layer_adv hn hb)

theorem layer_protocol (hn : b+2*h=n) (hb : 0 < b) (hε : 0 < ε) :
    ∃ K : ℝ,0 < K ∧ ∀ k : ℕ,0 < k → ∃ t : ℕ,(t:ℝ) ≤ exponent b h*k + K*third k ∧
      ∃ f,Transition (code (n:=n) (h:=h)) k t f ∧ ∀ x,1-ε ≤ (∏ i,target (x i))*f x := by
  obtain ⟨C⟩ := layer_device hn hb
  exact C.protocol target_sq (by unfold exponent;positivity) hε

end DirectProduct.Layers
