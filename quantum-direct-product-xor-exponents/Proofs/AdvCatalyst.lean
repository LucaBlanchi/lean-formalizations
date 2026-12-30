module

public import Proofs.AdvWitness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Turning a dual resource allocation into equal-cost phase catalysts. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset Layers
open scoped Classical
variable {X A W : Type} [Fintype W] {enc : X → Cube A} {F : Vec X} {d : ℝ}

def phaseMem (j : W → Option A) (x : Cube A) (v : Vec W) : Vec W :=
  fun i => phase x (j i) * v i

structure Catalyst (enc : X → Cube A) (F : Vec X) (d : ℝ) where
  Mem : Type
  [finite : Fintype Mem]
  j : Mem → Option A
  v : X → Vec Mem
  cost : ∀ x,dot (v x) (v x) = d
  equation : ∀ x y, F x*F y + dot (v x) (v y) =
    1 + dot (phaseMem j (enc x) (v x)) (phaseMem j (enc y) (v y))

attribute [instance] Catalyst.finite

theorem phaseMem_dot (j : W → Option A) (x : Cube A) (u v : Vec W) :
    dot (phaseMem j x u) (phaseMem j x v) = dot u v := by
  refine sum_congr rfl fun i _ => ?_
  rw [phaseMem,phaseMem,mul_mul_mul_comm,phase_sq,one_mul]

namespace Layers
variable [Fintype X] [Fintype A]

def masked (enc : X → Cube A) (F : Vec X) (w : Resources X A) (x : X)
    (a : Option A × X × Bool) : ℝ :=
  (if a.2.2 then 1 + F x * phase (enc x) a.1 else 1 - F x * phase (enc x) a.1) / 2 *
    w a.1 x a.2.1

theorem masked_norm (hf : ∀ x,F x*F x=1) (w : Resources X A) (x : X) :
    dot (masked enc F w x) (masked enc F w x) = (charge enc F w).2 x := by
  unfold dot
  rw [Fintype.sum_prod_type]
  change _ = ∑ i,dot (w i x) (w i x)
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  simp only [masked,ite_true,Bool.false_eq_true,ite_false]
  have h : (F x * phase (enc x) i)^2 = 1 := by rw [sq,mul_mul_mul_comm,hf,phase_sq,one_mul]
  linear_combination (w i x j)^2/2 * h

theorem masked_eq (w : Resources X A) (x y : X) :
    dot (masked enc F w x) (masked enc F w y) -
      dot (phaseMem Prod.fst (enc x) (masked enc F w x))
        (phaseMem Prod.fst (enc y) (masked enc F w y)) = (charge enc F w).1 x y := by
  unfold dot
  rw [←sum_sub_distrib,Fintype.sum_prod_type]
  change _ = ∑ i,cutWeight enc F i x y * dot (w i x) (w i y)
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type,dot,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  simp only [phaseMem,masked,ite_true,Bool.false_eq_true,ite_false,cutWeight]
  have h : (phase (enc x) i * phase (enc y) i)^2 = 1 := by
    rw [sq,mul_mul_mul_comm,phase_sq,phase_sq,one_mul]
  linear_combination -(F x * F y * w i x j * w i y j / 2) * h

theorem phase_witness [Nonempty X] (hi : Function.Injective enc) (hf : ∀ x,F x*F x=1) :
    Nonempty (Catalyst enc F (signedAdv enc F)) := by
  obtain ⟨w,hw⟩ := adv_resources hi hf
  refine ⟨⟨Option A × X × Bool,Prod.fst,masked enc F w,?_,?_⟩⟩
  · intro x
    rw [masked_norm hf,hw]
    rfl
  intro x y
  have he := masked_eq (F:=F) (enc:=enc) w x y
  rw [hw] at he
  change _ = 1 - F x * F y at he
  linarith

end Layers
end DirectProduct
