module

public import Proofs.Rounding
import Mathlib.Tactic.Positivity

/-! Controlled queries allow coherent superpositions of equal-budget
protocols. Input signs are absorbed in free diagonal gates. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset
open scoped Classical

variable {X A W I : Type} [Fintype W] [Fintype I] {t q : ℕ}
    {v : Cube A → Vec W}

theorem Pure.constant_zero (h : Pure A W t v) (he : t=0) (x y : Cube A) : v x = v y := by
  induction h with
  | start => rfl
  | free _ _ ih => simp only [ih he]
  | query => omega

theorem Pure.last (h : Pure A W t v) (he : t=q+1) :
    ∃ u p G,Pure A W q u ∧ ∀ x,v x = (G : Gate W).act (shift p u x) := by
  induction h with
  | start => omega
  | free _ G ih =>
    obtain ⟨u,p,H,hu,hv⟩ := ih he
    exact ⟨u,p,after G H,hu,fun x => by simp only [hv];rfl⟩
  | @query s u hu p _ =>
    have : s=q := by omega
    subst s
    exact ⟨u,p,gateId W,hu,fun _ => rfl⟩

def stack (a : Vec I) (v : I → Vec W) (j : I × W) := a j.1 * v j.1 j.2

theorem stack_dot (a b : Vec I) (v w : I → Vec W) :
    dot (stack a v) (stack b w) = ∑ i,a i * b i * dot (v i) (w i) := by
  simp only [dot,stack,Fintype.sum_prod_type,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

def controlled (G : I → Gate W) : Gate (I × W) where
  act := {
    toFun := fun a k => (G k.1).act (fun i => a (k.1,i)) k.2
    map_add' := by
      intro a b
      ext k
      rw [show (fun i => (a+b) (k.1,i)) = (fun i => a (k.1,i)) + (fun i => b (k.1,i)) from rfl,map_add];rfl
    map_smul' := by
      intro c a
      ext k
      rw [show (fun i => (c • a) (k.1,i)) = c • (fun i => a (k.1,i)) from rfl,map_smul];rfl }
  preserve u v := by
    simp only [dot,Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => (G i).preserve (fun j => u (i,j)) (fun j => v (i,j))

theorem stack_pure (a : Vec I) (ha : dot a a = 1) (v : I → Cube A → Vec W)
    (h : ∀ i,Pure A W q (v i)) : Pure A (I × W) q (fun x => stack a (fun i => v i x)) := by
  induction q generalizing v with
  | zero =>
    let x : Cube A := fun _ => false
    have e : (fun y => stack a (fun i => v i y)) = (fun _ : Cube A => stack a (fun i => v i x)) := by
      ext y j
      exact congrArg (fun w : Vec W => a j.1*w j.2) ((h j.1).constant_zero rfl y x)
    rw [e]
    refine .start _ ?_
    rw [stack_dot]
    simp only [fun i => (h i).norm x,mul_one];exact ha
  | succ q ih =>
    choose u p G hu he using fun i => (h i).last (q:=q) rfl
    convert ((ih u hu).query (fun k => p k.1 k.2)).free (controlled G) using 1
    ext x k
    change a k.1*v k.1 x k.2 = (G k.1).act (fun j => phase x (p k.1 j) * (a k.1 * u k.1 x j)) k.2
    have ee : (fun j => phase x (p k.1 j) * (a k.1 * u k.1 x j)) = a k.1 • shift (p k.1) (u k.1) x :=
      funext fun _ => mul_left_comm _ _ _
    rw [he,ee,map_smul];rfl

def signs (s : Vec W) (hs : ∀ i,s i*s i=1) : Gate W where
  act := {
    toFun := fun v i => s i * v i
    map_add' := by intros;ext;simp [mul_add]
    map_smul' := by intros;ext;simp [mul_left_comm] }
  preserve u v := by
    refine sum_congr rfl fun i _ => ?_
    change s i * u i * (s i * v i) = _
    rw [mul_mul_mul_comm,hs,one_mul]

theorem Pure.recode (h : Pure A W t v) (enc f : X → Cube A)
    (he : ∀ a : Option A,∃ b : Option A,∃ s : ℝ,s*s=1 ∧ ∀ x,phase (f x) a = s * phase (enc x) b) :
    ∃ u,Pure A W t u ∧ ∀ x,u (enc x) = v (f x) := by
  induction h with
  | start a ha => exact ⟨_,.start a ha,fun _ => rfl⟩
  | free _ G ih =>
    obtain ⟨u,hu,hh⟩ := ih
    exact ⟨_,hu.free G,fun x => by rw [hh]⟩
  | query _ p ih =>
    obtain ⟨u,hu,hh⟩ := ih
    choose b s hs e using fun i => he (p i)
    refine ⟨_,(hu.query b).free (signs s hs),?_⟩
    intro x;ext i
    simp only [hh,e,mul_assoc]
    rfl

end DirectProduct
