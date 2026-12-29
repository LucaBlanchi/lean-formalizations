module

public import Proofs.Reach
import Mathlib.Tactic.Linarith

/-! A passive feedback system. Its power-series coefficients are physically
obtainable query amplitudes with an orthogonal failure branch. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Transfer
open Finset
open scoped Classical

variable {X Y A I W : Type} {z : ℝ} {enc : X → Cube A}
    (T : Transfer enc Y z)

abbrev Port := Unit ⊕ T.Out ⊕ T.Mem

def startVec : Vec T.Port := Sum.elim (fun _ => 1) (Sum.elim 0 0)
def state (x : X) : Vec T.Port := Sum.elim 0 (Sum.elim (T.u x) (T.v x))
def memory (a : Vec T.Port) : Vec T.Mem := fun i => a (.inr (.inr i))
def terminal (a : Vec T.Port) : Vec T.Out := fun i => a (.inr (.inl i))
def loss (a : Vec T.Port) : Vec (Unit ⊕ T.Out) :=
  Sum.elim (fun i => a (.inl i)) (T.terminal a)
def put (u : Vec T.Mem) : Vec T.Port := Sum.elim 0 (Sum.elim 0 u)
def feed (x : X) (a : Vec T.Port) := T.put (flipMem T.j (enc x) (T.memory a))
def startPlus (x : X) := T.startVec + z • T.feed x (T.state x)

theorem port_dot (a b : Vec T.Port) :
    dot a b = dot (T.memory a) (T.memory b) + dot (T.loss a) (T.loss b) := by
  simp [memory,loss,terminal,dot,Fintype.sum_sum_type]
  ring

theorem feed_dot (x : X) (a : Vec T.Port) :
    dot (T.feed x a) (T.feed x a) = dot (T.memory a) (T.memory a) := by
  simp [feed,put,dot,Fintype.sum_sum_type,flipMem,mul_mul_mul_comm (phase _ _) _ (phase _ _),phase_sq]

theorem matching [Fintype X] : ∃ G : Gate T.Port,∀ x,G.act (T.startPlus x) = T.state x := by
  refine align _ _ ?_
  ext x y
  change dot (T.startPlus x) (T.startPlus y) = dot (T.state x) (T.state y)
  refine Eq.trans ?_ (Eq.trans (T.equation x y).symm ?_)
  · simp [startPlus,startVec,feed,put,state,dot,Fintype.sum_sum_type,
      mul_mul_mul_comm z _ z,mul_sum,sq]
    rfl
  simp [state,dot,Fintype.sum_sum_type]

variable (G : Gate T.Port)

def advance (x : X) (a : Vec T.Port) := G.act (T.feed x a)

def path (a : X → Vec T.Port) : ℕ → X → Vec T.Port
  | 0 => a
  | k+1 => fun x => T.advance G x (path a k x)

def impulse := T.path G (fun _ => G.act T.startVec)
def response := T.path G T.state

theorem path_bound (a : X → Vec T.Port) (k : ℕ) (x : X) :
    dot (T.path G a k x) (T.path G a k x) ≤ dot (a x) (a x) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    change dot (G.act (T.feed x (T.path G a k x))) (G.act (T.feed x (T.path G a k x))) ≤ _
    rw [G.preserve,feed_dot]
    exact le_trans (le_trans (le_add_of_nonneg_right (dot_nonneg _)) (T.port_dot _ _).ge) ih

theorem expansion (hG : ∀ x,G.act (T.startPlus x) = T.state x) (k : ℕ) (x : X) :
    T.response G k x = T.impulse G k x + z • T.response G (k+1) x := by
  induction k with
  | zero => simpa [startPlus,response,impulse,path,advance] using (hG x).symm
  | succ k ih =>
    change T.advance G x (T.response G k x) = T.advance G x (T.impulse G k x) +
      z • T.advance G x (T.response G (k+1) x)
    rw [ih,advance,advance,advance,← map_smul,← map_add]
    congr 1
    ext i
    rcases i with _|(_|i) <;>simp [feed,put,flipMem,memory];ring

theorem impulse_reach [Fintype X] (k : ℕ) : Reach enc k (T.impulse G k) := by
  induction k with
  | zero =>
    refine .start _ (G.act T.startVec) ?_
    rw [G.preserve]
    simp [startVec,dot,Fintype.sum_sum_type]
  | succ k ih =>
    have hm := ih.project (fun x => T.memory (T.impulse G k x))
      (fun x => T.loss (T.impulse G k x)) fun _ _ => T.port_dot _ _
    refine (hm.query T.j).rotate _ ?_
    intro x y
    change _ = dot (G.act (T.feed x (T.impulse G k x))) (G.act (T.feed y (T.impulse G k y)))
    rw [G.preserve]
    simp [feed,put,dot,Fintype.sum_sum_type]

end DirectProduct.Transfer
