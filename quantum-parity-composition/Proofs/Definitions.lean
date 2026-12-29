module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin

/-! Real phase queries with arbitrary mutually orthogonal active address
subspaces. The unassigned subspace is the idle part of a query. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical

abbrev Cube (A : Type) := A → Bool
abbrev Vec (W : Type) := W → ℝ
abbrev Op (W : Type) := Vec W →ₗ[ℝ] Vec W
abbrev CircuitFn (A W : Type) := Cube A → Vec W → Vec W

def sign (x : Bool) : ℝ := if x then -1 else 1

variable {W A B : Type} [Fintype W] [Fintype A] [Fintype B]

def inner (u v : Vec W) := ∑ i, u i * v i

structure Gate (W : Type) [Fintype W] where
  act : Op W
  preserve : ∀ u v, inner (act u) (act v) = inner u v

structure Oracle (A W : Type) [Fintype W] where
  part : A → Op W
  adj : ∀ i u v, inner (part i u) v = inner u (part i v)
  idem : ∀ i u, part i (part i u) = part i u
  disjoint : ∀ i j, i ≠ j → ∀ u, part i (part j u) = 0

def Oracle.step (P : Oracle A W) (x : Cube A) (v : Vec W) :=
  v + ∑ i, (sign (x i)-1) • P.part i v

inductive Circuit (A W : Type) [Fintype A] [Fintype W] : ℕ → CircuitFn A W → Prop
  | start : Circuit A W 0 (fun _ v => v)
  | free {q U} (h : Circuit A W q U) (G : Gate W) : Circuit A W q (fun x v => G.act (U x v))
  | query {q U} (h : Circuit A W q U) (P : Oracle A W) :
      Circuit A W (q+1) (fun x v => P.step x (U x v))

def combine (x : Cube A) (y : Cube B) : Cube (A ⊕ B) := Sum.elim x y

def xorFn (f : Cube A → Bool) (g : Cube B → Bool) (z : Cube (A ⊕ B)) :=
  Bool.xor (f (z ∘ .inl)) (g (z ∘ .inr))

def parity (A : Type) [Fintype A] (x : Cube A) := decide ((#{i | x i = true}) % 2 = 1)

/-- Characters with repetitions allowed. Their real span gives the
multilinear polynomials of degree strictly below d on the sign cube. -/
def character {n : ℕ} (a : Fin n → A) (x : Cube A) := ∏ j, sign (x (a j))

def low (A : Type) (d : ℕ) : Submodule ℝ (Vec (Cube A)) :=
  Submodule.span ℝ {u | ∃ n < d, ∃ a : Fin n → A, u = character a}

def strict (f : Cube A → Bool) (u : Vec (Cube A)) := ∀ x, 0 < sign (f x)*u x

def td (f : Cube A → Bool) := sInf {n : ℕ | ∃ u ∈ low A (n+1), strict f u}

def dual (ψ : Vec (Cube B)) (d : ℕ) :=
  (∑ y, |ψ y|) = 1 ∧ ∀ u ∈ low B d, inner ψ u = 0

def amplitude (f : Cube A → Bool) (ε : ℝ) (t : ℕ) :=
  ∃ (W : Type) (_ : Fintype W) (U : CircuitFn A W) (a b : Vec W),
    Circuit A W t U ∧ inner a a = 1 ∧ inner b b = 1 ∧
    ∀ x, 1-2*ε ≤ sign (f x)*inner b (U x a)

def phase (f : Cube A → Bool) (t : ℕ) :=
  ∃ (W : Type) (_ : Fintype W) (U : CircuitFn A W) (a b : Vec W),
    Circuit A W t U ∧ inner a a = 1 ∧ inner b b = 1 ∧
    ∀ x, U x a = sign (f x) • b

def decision (f : Cube A → Bool) (ε : ℝ) (t : ℕ) :=
  ∃ (W : Type) (_ : Fintype W) (U : CircuitFn A W) (a : Vec W) (M : Gate W),
    Circuit A W t U ∧ inner a a = 1 ∧ (∀ u, M.act (M.act u) = u) ∧
    ∀ x, 1-2*ε ≤ sign (f x)*inner (U x a) (M.act (U x a))

def L (f : Cube A → Bool) (ε : ℝ) := sInf {t | amplitude f ε t}
def L₀ (f : Cube A → Bool) := sInf {t | phase f t}
def Q (f : Cube A → Bool) (ε : ℝ) := sInf {t | decision f ε t}
def error (f : Cube A → Bool) (t : ℕ) := sInf {ε : ℝ | 0 ≤ ε ∧ decision f ε t}

end ParityComposition
