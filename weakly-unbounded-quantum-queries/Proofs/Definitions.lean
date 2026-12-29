module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Span.Basic

/-! Query models on finite Boolean cubes. Adaptive and one-batch quantum
circuits use real amplitudes and the answer eigenbasis. -/
@[expose] public section
noncomputable section
namespace WeakQueries

abbrev Bit := ZMod 2
abbrev Cube (A : Type) := A → Bit
abbrev Signal (A : Type) := Cube A → ℝ
abbrev Model (A : Type) := ℕ → Signal A → Prop

variable {A W : Type} [Fintype W]

def sign (x : Bit) : ℝ := if x = 0 then 1 else -1

def address (x : Cube A) : Option A → ℝ
  | none => 1
  | some i => sign (x i)

/-- A list of queries, padded with inactive addresses when needed. -/
abbrev Path (A : Type) (q : ℕ) := Fin q → Option A

def phase {q : ℕ} (p : Path A q) (x : Cube A) : ℝ := ∏ i, address x (p i)

def inner (u v : W → ℝ) : ℝ := ∑ i, u i * v i

structure Gate (W : Type) [Fintype W] where
  act : (W → ℝ) →ₗ[ℝ] (W → ℝ)
  preserve : ∀ u v, inner (act u) (act v) = inner u v

/-- An inactive address permits inverse-free padding of shorter runs. -/
inductive Run (A W : Type) [Fintype W] : ℕ → (Cube A → W → ℝ) → Prop
  | start (v : W → ℝ) (hv : inner v v = 1) : Run A W 0 (fun _ => v)
  | free {q v} (h : Run A W q v) (U : Gate W) : Run A W q (fun x => U.act (v x))
  | query {q v} (h : Run A W q v) (p : W → Option A) :
      Run A W (q+1) (fun x w => address x (p w) * v x w)

/-- A single phase batch followed by an input-independent gate. -/
def Batch (A W : Type) [Fintype W] (q : ℕ) (v : Cube A → W → ℝ) : Prop :=
  ∃ (u : W → ℝ) (p : W → Path A q) (U : Gate W), inner u u = 1 ∧
    ∀ x, v x = U.act (fun i => phase (p i) x * u i)

/-- Expected sign of a two-branch interference measurement. -/
def interfere (B : ∀ W : Type, [Fintype W] → ℕ → (Cube A → W → ℝ) → Prop) : Model A :=
  fun q p => ∃ (W : Type) (_ : Fintype W) (u v : Cube A → W → ℝ),
    B W q u ∧ B W q v ∧ p = fun x => inner (u x) (v x)

inductive Tree (A : Type) : Model A
  | leaf (q : ℕ) (b : Bit) : Tree A q (fun _ => sign b)
  | query {q p r} (i : A) (l : Tree A q p) (h : Tree A q r) :
      Tree A (q+1) (fun x => if x i = 0 then p x else r x)

/-- Finite classical randomization, paid for through its worst-case depth. -/
inductive Mix (P : Model A) (q : ℕ) : Signal A → Prop
  | pure {p} (h : P q p) : Mix P q p
  | average {I : Type} [Fintype I] (w : I → ℝ) (h : ∀ i, 0 ≤ w i)
      (total : ∑ i, w i = 1) (p : I → Signal A) (alg : ∀ i, Mix P q (p i)) :
      Mix P q (fun x => ∑ i, w i*p i x)

def classical (A : Type) : Model A := Mix (Tree A)
def adaptive (A : Type) : Model A := Mix (interfere (Run A))
def parallel (A : Type) : Model A := Mix (interfere (Batch A))

def feasible (P : Model A) (f : Cube A → Bit) (q : ℕ) (b : ℝ) : Prop :=
  0 < b ∧ b ≤ 1 ∧ ∃ p, P q p ∧ ∀ x, b ≤ sign (f x)*p x

def budget (q : ℕ) (b : ℝ) : ℝ := q + Real.logb 2 (1/b)

def cost (P : Model A) (f : Cube A → Bit) : ℝ :=
  sInf {c | ∃ q b, feasible P f q b ∧ c = budget q b}

def nonconstant (f : Cube A → Bit) : Prop := ∃ x y, f x ≠ f y

def peak (P : ∀ A : Type, Model A) (n : ℕ) :=
  sSup {z | ∃ f : Cube (Fin n) → Bit, nonconstant f ∧
    z = cost (classical (Fin n)) f / cost (P (Fin n)) f}

end WeakQueries
