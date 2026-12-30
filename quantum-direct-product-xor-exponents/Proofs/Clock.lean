module

public import Proofs.AdvCatalyst
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A clocked unitary with one scalar input and output channel. Cascades use
one query per tick, independent of the number of stages. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset Layers
open scoped Classical

structure Clock {X A : Type} (enc : X → Cube A) where
  Mem : Type
  [finite : Fintype Mem]
  j : Mem → Option A
  step : X → ℝ → Vec Mem → ℝ × Vec Mem
  energy : ∀ x y a b u v,
    (step x a u).1*(step y b v).1 + dot (step x a u).2 (step y b v).2 =
    a*b + dot (phaseMem j (enc x) u) (phaseMem j (enc y) v)

attribute [instance] Clock.finite

namespace Clock
variable {X A : Type} {enc : X → Cube A} {n : ℕ}

def joinPort {W : Type} (a : ℝ) (u : Vec W) : Vec (Unit ⊕ W) :=
  Sum.elim (fun _ => a) u

theorem join_dot {W : Type} [Fintype W] (a b : ℝ) (u v : Vec W) :
    dot (joinPort a u) (joinPort b v) = a*b + dot u v := by
  simp [joinPort,dot]

def separatePort {W : Type} (v : Vec (Unit ⊕ W)) : ℝ × Vec W :=
  (v (.inl ()),v ∘ Sum.inr)

theorem port_round {W : Type} (v : Vec (Unit ⊕ W)) :
    joinPort (separatePort v).1 (separatePort v).2 = v := by
  ext i;cases i <;>rfl

def fromGate {W : Type} [Fintype W] (enc : X → Cube A) (j : W → Option A)
    (G : Gate (Unit ⊕ W)) : Clock enc where
  Mem := W
  j := j
  step x a u := separatePort (G.act (joinPort a (phaseMem j (enc x) u)))
  energy x y a b u v := by
    rw [← join_dot,port_round,port_round,G.preserve,join_dot]

def parallelAddr {W I : Type} (j : W → Option A) (k : I → Option (Fin n × A)) :
    W ⊕ I → Option (Fin (n+1) × A) :=
  Sum.elim (fun i => (j i).map (fun a => (0,a))) (fun i => (k i).map (fun p => (p.1.succ,p.2)))

theorem parallel_mem {W I : Type} (j : W → Option A) (k : I → Option (Fin n × A))
    (x : Word X (n+1)) (v : Vec (W ⊕ I)) :
    phaseMem (parallelAddr j k) (codes enc (n+1) x) v =
    Sum.elim (phaseMem j (enc (x 0)) (v ∘ Sum.inl))
      (phaseMem k (codes enc n (tail x)) (v ∘ Sum.inr)) := by
  ext i
  cases i with
  | inl i => simp only [phaseMem,parallelAddr,Sum.elim_inl];cases j i <;>rfl
  | inr i => simp only [phaseMem,parallelAddr,Sum.elim_inr];cases k i <;>rfl

def cascade (C : Clock enc) (D : Clock (codes enc n)) : Clock (codes enc (n+1)) where
  Mem := C.Mem ⊕ D.Mem
  j := parallelAddr C.j D.j
  step x a u :=
    let l := C.step (x 0) a (u ∘ Sum.inl)
    let r := D.step (tail x) l.1 (u ∘ Sum.inr)
    (r.1,Sum.elim l.2 r.2)
  energy x y a b u v := by
    dsimp only
    rw [parallel_mem,parallel_mem,dot_join,dot_join]
    linear_combination C.energy (x 0) (y 0) a b (u ∘ Sum.inl) (v ∘ Sum.inl) +
      D.energy (tail x) (tail y) (C.step (x 0) a (u ∘ Sum.inl)).1
        (C.step (y 0) b (v ∘ Sum.inl)).1 (u ∘ Sum.inr) (v ∘ Sum.inr)

def blank (enc : X → Cube A) : Clock (codes enc 0) where
  Mem := Empty
  j := Empty.elim
  step _ a _ := (a,0)
  energy := by intros;simp [dot]

def chain (C : Clock enc) : ∀ n : ℕ, Clock (codes enc n)
  | 0 => blank enc
  | n+1 => C.cascade (chain C n)

abbrev Signal := ℕ → ℝ

variable (C : Clock enc)
def mem (x : X) (s : Signal) : ℕ → Vec C.Mem
  | 0 => 0
  | t+1 => (C.step x (s t) (mem x s t)).2

def output (x : X) (s : Signal) : Signal :=
  fun t => (C.step x (s t) (C.mem x s t)).1

theorem step_actual (x : X) (s : Signal) (t : ℕ) :
    C.step x (s t) (C.mem x s t) = (C.output x s t,C.mem x s (t+1)) := rfl

theorem cascade_mem (D : Clock (codes enc n)) (x : Word X (n+1)) (s : Signal) (t : ℕ) :
    (C.cascade D).mem x s t =
      Sum.elim (C.mem (x 0) s t) (D.mem (tail x) (C.output (x 0) s) t) := by
  induction t with
  | zero => ext i;cases i <;>rfl
  | succ t ih => rw [mem,ih];rfl

theorem cascade_output (D : Clock (codes enc n)) (x : Word X (n+1)) (s : Signal) :
    (C.cascade D).output x s = D.output (tail x) (C.output (x 0) s) := by
  ext t
  rw [output,C.cascade_mem]
  rfl

theorem chain_step (x : Word X (n+1)) (s : Signal) :
    (C.chain (n+1)).output x s = (C.chain n).output (tail x) (C.output (x 0) s) := by
  rw [chain,cascade_output]

theorem local_energy (x : X) (a b : ℝ) (u v : Vec C.Mem) :
    ((C.step x a u).1-(C.step x b v).1)^2 +
      dot ((C.step x a u).2-(C.step x b v).2) ((C.step x a u).2-(C.step x b v).2) =
      (a-b)^2 + dot (u-v) (u-v) := by
  have he (c d : ℝ) (w z : Vec C.Mem) := C.energy x x c d w z
  simp only [phaseMem_dot] at he
  rw [dot_sub,sub_right,sub_right,dot_sub u,sub_right,sub_right]
  linear_combination he a a u u - he a b u v - he b a v u + he b b v v

def power (t : ℕ) (s : Signal) := ∑ i ∈ range t,(s i)^2

theorem stable (x : X) (s u : Signal) (t : ℕ) :
    power t (C.output x s - C.output x u) ≤ power t (s-u) := by
  let m := fun t => C.mem x s t - C.mem x u t
  suffices power t (C.output x s - C.output x u) + dot (m t) (m t) = power t (s-u) by
    exact (le_add_of_nonneg_right (dot_nonneg _)).trans this.le
  induction t with
  | zero => simp [power,m,mem]
  | succ t ih =>
    unfold power at *
    rw [sum_range_succ,sum_range_succ,←ih]
    dsimp only [m,Pi.sub_apply]
    have he := C.local_energy x (s t) (u t) (C.mem x s t) (C.mem x u t)
    rw [step_actual,step_actual] at he
    dsimp only at he
    linarith

end Clock
end DirectProduct
