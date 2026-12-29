module

public import Proofs.Definitions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! A finite phase-query model for search. The workspace need not have
a common size across randomized branches. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset
open scoped Classical

abbrev Vec (W : Type) := W → ℝ
abbrev Cube (A : Type) := A → Bool

def dot {W : Type} [Fintype W] (a b : Vec W) := ∑ i,a i*b i

structure Gate (W : Type) [Fintype W] where
  act : Vec W →ₗ[ℝ] Vec W
  preserve : ∀ u v,dot (act u) (act v) = dot u v

def phase {A : Type} (x : Cube A) : Option A → ℝ
  | none => 1
  | some i => if x i then -1 else 1

inductive Pure (A W : Type) [Fintype W] : ℕ → (Cube A → Vec W) → Prop
  | start (a : Vec W) (ha : dot a a = 1) : Pure A W 0 (fun _ => a)
  | free {q v} (h : Pure A W q v) (G : Gate W) : Pure A W q (fun x => G.act (v x))
  | query {q v} (h : Pure A W q v) (p : W → Option A) :
      Pure A W (q+1) (fun x j => phase x (p j)*v x j)

variable {X Y A W : Type} {n : ℕ}

def input (enc : X → Cube A) (x : Word X n) : Cube (Fin n × A) := fun j => enc (x j.1) j.2

def success [Fintype W] (enc : X → Cube A) (R : X → Y → Prop)
    (v : Cube (Fin n × A) → Vec W) (o : W → Word Y n) (x : Word X n) :=
  ∑ w,if ∀ i,R (x i) (o w i) then (v (input enc x) w)^2 else 0

inductive Search (enc : X → Cube A) (R : X → Y → Prop) (n q : ℕ) :
    (Word X n → ℝ) → Prop
  | pure (W : Type) [Fintype W] (t : ℕ) (ht : t ≤ q) (v : Cube (Fin n × A) → Vec W)
      (hv : Pure (Fin n × A) W t v) (o : W → Word Y n) : Search enc R n q (success enc R v o)
  | random (I : Type) [Fintype I] [Nonempty I] (f : I → Word X n → ℝ)
      (h : ∀ i,Search enc R n q (f i)) : Search enc R n q (mix f)

def tasks (enc : X → Cube A) (R : X → Y → Prop) (r : ℝ) : Games X :=
  fun n => {f | Search enc R n ⌊r*n⌋₊ f}

end DirectProduct
