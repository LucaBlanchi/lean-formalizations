module

public import Proofs.Symmetry
import Mathlib.Tactic.Linarith

/-! Equivalence with an ordinary signed measurement. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset
open scoped Classical

variable {X A W : Type} [Fintype W] {n t : ℕ} {enc : X → Cube A}

def splitVector (u v : Vec W) (i : Bool × W) :=
  if i.1 then (u i.2 - v i.2)/2 else (u i.2 + v i.2)/2

def label (i : Bool × W) : ℝ := if i.1 then -1 else 1

theorem split_dot (a b c d : Vec W) :
    dot (splitVector a b) (splitVector c d) = dot a c/2 + dot b d/2 := by
  simp only [dot,Fintype.sum_prod_type,Fintype.sum_bool,splitVector,Bool.false_eq_true,
    ite_false,ite_true,div_eq_mul_inv,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun _ _ => ?_
  ring

theorem split_read (a b : Vec W) :
    ∑ i,label i*(splitVector a b i)^2 = dot a b := by
  simp only [dot,Fintype.sum_prod_type,Fintype.sum_bool,splitVector,label,Bool.false_eq_true,
    ite_false,ite_true,← sum_add_distrib]
  refine sum_congr rfl fun _ _ => ?_
  ring

theorem measurement [Fintype A] {f : Word X n → ℝ} :
    Interfere enc n t f ↔ Decision enc n t f := by
  constructor
  · rintro ⟨I,_,u,v,hu,hv,he⟩
    let a (b : Bool) := if b then v else u
    have hc : dot pairAmp pairAmp = 1 := by
      simp [dot,pairAmp]
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have hm (i : Bool) : Pure _ _ t (a i) := by cases i <;>simp [a,hu,hv]
    let w x := stack pairAmp (fun i => a i x)
    let d x := splitVector (u x) (v x)
    have hg : gram w = gram d := by
      ext x y
      change dot (w x) (w y) = dot (d x) (d y)
      have hs : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1/2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      unfold w d
      rw [stack_dot,split_dot]
      simp [pairAmp,a,hs]
      ring
    obtain ⟨G,hG⟩ := align w d hg
    refine ⟨_,inferInstance,_,label,(stack_pure _ hc a hm).free G,?_,?_⟩
    · rintro ⟨i,j⟩;cases i <;>simp [label]
    intro x
    change f x = ∑ i,label i*(G.act (w (input enc x)) i)^2
    rw [hG,he];exact (split_read _ _).symm
  rintro ⟨I,_,u,o,hu,ho,he⟩
  refine ⟨I,inferInstance,_,_,hu,hu.free (signs o ho),?_⟩
  intro x
  rw [he]
  refine sum_congr rfl fun i _ => ?_
  simp [signs,sq,mul_left_comm]

end DirectProduct
