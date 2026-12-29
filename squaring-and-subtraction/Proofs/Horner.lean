module

public import Proofs.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Adjoining a register expands the ring one variable at a time. -/
@[expose] public section
noncomputable section
namespace AMC.Simulation
open Finset
open scoped Classical

variable {I : Type} {r M u v : I → ℕ} {x y w : I → ℤ} {R : Subring (I → ℤ)} {X : I → ℤ}


inductive Form (R : Subring (I → ℤ)) (X : I → ℤ) : (I → ℤ) → Prop
 | zero : Form R X 0
 | next {x y : I → ℤ} (hx : x∈R) (hy : Form R X y) : Form R X (x+X*y)

theorem Form.old (hx : x ∈ R) : Form R X x := by
  simpa using Form.next hx (Form.zero (X:=X))

theorem Form.add (hx : Form R X x) (hy : Form R X y) : Form R X (x+y) := by
  induction hx generalizing y with
  | zero => simpa
  | @next a b ha _ ih =>
    cases hy with
    | zero => simpa using Form.next ha (ih Form.zero)
    | @next c d hc hd =>
      rw [show (a+X*b)+(c+X*d) = (a+c)+X*(b+d) by ring]
      exact Form.next (R.add_mem ha hc) (ih hd)

theorem Form.lmul (hx : x∈R) (hy : Form R X y) : Form R X (x*y) := by
  induction hy with
  | zero => simpa using Form.zero (X:=X) (R:=R)
  | @next a b ha _ ih =>
    rw [mul_add,mul_left_comm x X b]
    exact .next (R.mul_mem hx ha) ih

theorem Form.mul (hx : Form R X x) (hy : Form R X y) : Form R X (x*y) := by
  induction hx with
  | zero => simpa using Form.zero (X:=X) (R:=R)
  | @next a b ha _ ih =>
    rw [add_mul,mul_assoc]
    exact (Form.lmul ha hy).add (by simpa using Form.next R.zero_mem ih)

def extended (R : Subring (I → ℤ)) (X : I → ℤ) : Subring (I → ℤ) where
  carrier := {x | Form R X x}
  zero_mem' := .zero
  one_mem' := .old R.one_mem
  neg_mem' := by intro x hx;simpa using Form.lmul (R.neg_mem R.one_mem) (show Form R X x from hx)
  add_mem' := fun hx hy => Form.add hx hy
  mul_mem' := fun hx hy => Form.mul hx hy

theorem Form.subst (hx : Form R X x) (hw : w∈R) :
    ∃ z ∈ R, ∀ i, X i = w i → x i=z i := by
  induction hx with
  | zero => exact ⟨_,R.zero_mem,fun _ _ => rfl⟩
  | next ha _ ih =>
    obtain ⟨z,hz,he⟩ := ih
    exact ⟨_,R.add_mem ha (R.mul_mem hw hz),fun i hi => by simp [hi,he i hi]⟩

theorem Form.size (hr : Regular r M R) (hx : Form R (lift u) x) (hu : M ≤ u) :
    ∃ d : ℕ, ∀ i, mag x i ≤ u i^d := by
  induction hx with
  | zero => exact ⟨0,fun _ => Nat.zero_le _⟩
  | @next a b ha _ ih =>
    obtain ⟨p,hp⟩ := hr.size _ ha
    obtain ⟨q,hq⟩ := ih
    let d := max p (q+1)
    refine ⟨d+1,fun i => ?_⟩
    have hh := (hr.large i).trans (hu i)
    have h₁ := (hp i).trans ((Nat.pow_le_pow_left (hu i) p).trans
      (Nat.pow_le_pow_right (by omega) (show p≤d from le_max_left _ _)))
    have h₂ : (u i:ℕ) * mag b i ≤ u i^d := by
      refine (Nat.mul_le_mul_left (u i) (hq i)).trans ?_
      rw [←pow_succ']
      exact Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    change (a i + ↑(u i) * b i).natAbs ≤ _
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul,Int.natAbs_natCast,pow_succ]
    have := Nat.mul_le_mul_left (u i^d) hh
    unfold mag at *
    omega

end AMC.Simulation
