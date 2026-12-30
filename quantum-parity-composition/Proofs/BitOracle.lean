module

public import Proofs.ComplexExtraction
import Mathlib.Tactic.Linarith

/-! A standard two-valued answer register, with the input bit XORed
into that register. Idle addresses act as the identity. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical
variable {A W : Type} [Fintype W] {q : ℕ}

def bitCall (p : W → Option A) (x : Cube A) (v : Bool × W → ℂ) (i : Bool × W) :=
  v (Bool.xor i.1 ((p i.2).elim false x),i.2)

inductive BitCircuit (A W : Type) [Fintype W] : ℕ → CCircuitFn A (Bool × W) → Prop
  | start : BitCircuit A W 0 (fun _ z => z)
  | free {q U} (h : BitCircuit A W q U) (G : UnitaryGate (Bool × W)) :
      BitCircuit A W q (fun x z => G.act (U x z))
  | query {q U} (h : BitCircuit A W q U) (p : W → Option A) :
      BitCircuit A W (q+1) (fun x z => bitCall p x (U x z))

namespace Answer

def hadamard (W : Type) [Fintype W] : Gate (Bool × W) where
  act :=
    { toFun := fun v i => (√2)⁻¹*(v (false,i.2) + sign i.1*v (true,i.2))
      map_add' := by intro u v;ext;simp;ring
      map_smul' := by intro c v;ext;simp;ring }
  preserve u v := by
    simp only [inner,Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h : (√2)⁻¹*(√2)⁻¹ = (2:ℝ)⁻¹ := by
      rw [← mul_inv,Real.mul_self_sqrt (by norm_num)]
    simp only [LinearMap.coe_mk,AddHom.coe_mk,sign_true,sign_false]
    rw [mul_mul_mul_comm,mul_mul_mul_comm (√2)⁻¹ _ (√2)⁻¹,h]
    ring

def H (W : Type) [Fintype W] := (hadamard W).complexify

theorem H_apply (v : Bool × W → ℂ) (i : Bool × W) :
    (H W).act v i = ((√2:ℝ)⁻¹:ℂ)*(v (false,i.2) + (sign i.1:ℂ)*v (true,i.2)) := by
  apply Complex.ext <;>simp [H,Gate.complexify,complexLift,hadamard]
  all_goals left;field_simp;norm_num

theorem H_twice (v : Bool × W → ℂ) : (H W).act ((H W).act v) = v := by
  have h : ((√2:ℝ)⁻¹:ℂ)*((√2:ℝ)⁻¹:ℂ) = (2:ℂ)⁻¹ := by
    rw [← mul_inv,← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)]
    norm_num
  funext ⟨b,j⟩
  cases b <;>simp only [H_apply,sign_true,sign_false,Complex.ofReal_neg,Complex.ofReal_one]
  · linear_combination (2*v (false,j)) * h
  · linear_combination (2*v (true,j)) * h

def addr (p : W → Option A) (i : Bool × W) := if i.1 then p i.2 else none

theorem intertwine (p : W → Option A) (x : Cube A) (v : Bool × W → ℂ) :
    (H W).act (bitCall p x v) =
      fun i => (letter x (addr p i):ℂ)*(H W).act v i := by
  funext ⟨b,j⟩
  rw [H_apply]
  cases e : p j with
  | none => cases b <;>simp [bitCall,addr,e,H_apply,letter]
  | some i => cases b <;>cases u : x i <;>simp [bitCall,addr,e,u,H_apply,letter] <;>ring

theorem standard {U : CCircuitFn A (Bool × W)} (h : BitCircuit A W q U) :
    CCircuit A (Bool × W) q U := by
  induction h with
  | start => exact .start
  | free _ G ih => exact ih.free G
  | query _ p ih =>
    convert ((ih.free (H W)).query (addr p)).free (H W) using 1
    funext x v
    rw [← intertwine,H_twice]

end Answer
end ParityComposition
