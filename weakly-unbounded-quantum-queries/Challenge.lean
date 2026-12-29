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



def measured {A : Type}
    (B : ∀ W : Type, [Fintype W] → ℕ → (Cube A → W → ℝ) → Prop) : Model A :=
  fun q p => ∃ (W : Type) (_ : Fintype W) (u : Cube A → W → ℝ) (M : Gate W),
    B W q u ∧ (∀ y, M.act (M.act y) = y) ∧ p = fun x => inner (u x) (M.act (u x))

def standard (A : Type) := Mix (measured (Run A))
def oneBatch (A : Type) := Mix (measured (Batch A))


open scoped Classical

def dimension (D : ℕ) (A : Type) : Model A :=
  Mix fun q p => ∃ (W : Type) (_ : Fintype W) (u : Cube A → W → ℝ) (M : Gate W),
    Fintype.card W ≤ D ∧ Run A W q u ∧ (∀ y, M.act (M.act y) = y) ∧
    p = fun x => inner (u x) (M.act (u x))

def routed {W A : Type} [Fintype W] [Fintype A] (p : W → Option A) : Prop :=
  (∀ i j a, p i = some a → p j = some a → i=j) ∧
  Fintype.card {i // p i = none} ≤ Fintype.card A

inductive Register (A W : Type) [Fintype A] [Fintype W] : ℕ → (Cube A → W → ℝ) → Prop
  | start (v : W → ℝ) (hv : inner v v = 1) : Register A W 0 (fun _ => v)
  | free {q v} (h : Register A W q v) (U : Gate W) : Register A W q (fun x => U.act (v x))
  | query {q v} (h : Register A W q v) (p : W → Option A) (hr : routed p) :
      Register A W (q+1) (fun x w => address x (p w) * v x w)

def pureRegister (A : Type) [Fintype A] : Model A :=
  fun q p => ∃ (W : Type) (_ : Fintype W) (u : Cube A → W → ℝ) (M : Gate W),
    Fintype.card W ≤ 2*Fintype.card A ∧ Register A W q u ∧
    (∀ y, M.act (M.act y) = y) ∧ p = fun x => inner (u x) (M.act (u x))



/-- Only functions admitting a finite protocol in P contribute to its
separation. An infinite denominator cannot improve the supremum. -/
def comparison {n : ℕ} (P : Model (Fin n)) :=
  sSup {z | ∃ f : Cube (Fin n) → Bit, nonconstant f ∧ (∃ q b, feasible P f q b) ∧
    z = cost (oneBatch (Fin n)) f / cost P f}


open Finset
section
variable {V : Type} [AddCommGroup V] {m : ℕ}


variable {V A : Type} [AddCommGroup V] {m : ℕ}

def before (a : Fin m → V) (n : ℕ) := ∑ i, if i.val < n then a i else 0

end

namespace Window

open Finset
open scoped Classical

variable {V : Type} [AddCommGroup V] [Fintype V] {r s q : ℕ} 


abbrev Seq (r s : ℕ) := Fin r ⊕ Fin s
abbrev Lab (r s : ℕ) := Seq r s ⊕ Fin s
abbrev Addr (r s : ℕ) (V : Type) := (Lab r s ⊕ Fin r) × V

def addr (i : Lab r s) (x : V) : Addr r s V := (.inl i, x)
def raw (i : Fin r) (x : V) : Addr r s V := (.inr i, x)

def acc (a : Fin r → V) (i : Fin r) := before a (i.val+1)
def later (a : Fin r → V) (b : Fin s → V) (i : Fin s) := acc b i + before a r
def pref (a : Seq r s → V) : Seq r s → V :=
  Sum.elim (acc (a ∘ Sum.inl)) (later (a ∘ Sum.inl) (a ∘ Sum.inr))

def evaluate (x : Cube (Addr r s V)) (z : Seq r s → V) : Bit :=
  (∑ i, x (raw i (z (.inl i)))) + ∑ j, x (addr (.inr j) (z (.inr j)))

def indexed (d r s : ℕ) (x : Cube (Addr r s (Cube (Fin d)))) : Bit :=
  if h : ∃ a : Lab r s → Cube (Fin d), ∀ i y, x (addr i y) = ∑ j, a i j * y j
  then evaluate x (pref (h.choose ∘ Sum.inl)) else 1

end Window

open Real Filter Topology

theorem measurement_equivalence (A : Type) :
    standard A = adaptive A ∧ oneBatch A = parallel A := by sorry

theorem attainable {A : Type} [Fintype A] (f : Cube A → Bit) :
    (∃ q b, feasible (classical A) f q b) ∧ (∃ q b, feasible (standard A) f q b) ∧
    (∃ q b, feasible (oneBatch A) f q b) ∧
    (nonconstant f → 1 ≤ cost (standard A) f ∧ 1 ≤ cost (oneBatch A) f) := by sorry

theorem classical_upper {A : Type} [Fintype A] (f : Cube A → Bit) :
    cost (classical A) f ≤ (2+logb 2 ((Fintype.card A:ℝ)+1))*cost (standard A) f ∧
    cost (classical A) f ≤ (2+logb 2 ((Fintype.card A:ℝ)+1)/2)*cost (oneBatch A) f := by sorry

theorem finite_family {d n : ℕ} (hd : 2 ≤ d) (hn : 4*d^2*2^d ≤ n) :
    ∃ f : Cube (Fin n) → Bit, nonconstant f ∧
      2*(d:ℝ)^2*d ≤ cost (classical (Fin n)) f ∧
      cost (standard (Fin n)) f ≤ 2*(d:ℝ)^2+9*d ∧
      cost (oneBatch (Fin n)) f ≤ 4*(d:ℝ)^2+8*d := by sorry

theorem joint_separation {n : ℕ} (hn : 3200 ≤ n) :
    ∃ f : Cube (Fin n) → Bit, nonconstant f ∧
      logb 2 n - 15 - 2*logb 2 (logb 2 n) ≤ cost (classical (Fin n)) f / cost (standard (Fin n)) f ∧
      (logb 2 n - 15 - 2*logb 2 (logb 2 n))/2 ≤
        cost (classical (Fin n)) f / cost (oneBatch (Fin n)) f := by sorry

theorem sharp_ratios :
    Tendsto (fun n : ℕ => peak standard n/logb 2 n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => peak oneBatch n/logb 2 n) atTop (𝓝 (1/2)) := by sorry

theorem classical_obstruction (K : ℝ) :
    ∃ n : ℕ, ∃ f : Cube (Fin n) → Bit,
      nonconstant f ∧ K*cost (standard (Fin n)) f < cost (classical (Fin n)) f := by sorry

theorem parallel_simulation {A : Type} [Fintype A] (f : Cube A → Bit) :
    cost (oneBatch A) f ≤ (1+logb 2 ((Fintype.card A:ℝ)+1))*cost (standard A) f := by sorry

theorem adaptive_gap (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∃ f : Cube (Fin n) → Bit, nonconstant f ∧
        (1/2-ε)*logb 2 n ≤ cost (oneBatch (Fin n)) f / cost (standard (Fin n)) f) ∧
      (∀ f : Cube (Fin n) → Bit, nonconstant f →
        cost (oneBatch (Fin n)) f / cost (standard (Fin n)) f ≤ (1+ε)*logb 2 n) := by sorry

theorem bounded_simulation {A : Type} {q D : ℕ} {p : Signal A} (h : dimension D A (q+1) p) :
    oneBatch A (q+1) (fun x => p x / Real.sqrt D^q) := by sorry

theorem register_attainable {A : Type} [Fintype A] [Nonempty A] {D : ℕ}
    (hD : 2*Fintype.card A ≤ D) (f : Cube A → Bit) :
    (∃ q b, feasible (pureRegister A) f q b) ∧ (∃ q b, feasible (dimension D A) f q b) := by sorry

theorem sharp_space {D : ℕ → ℕ} (hD : ∀ᶠ n in atTop, 2*n ≤ D n)
    (hl : Tendsto (fun n => logb 2 (D n)/logb 2 n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => comparison (dimension (D n) (Fin n))/logb 2 n) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n : ℕ => comparison (pureRegister (Fin n))/logb 2 n) atTop (𝓝 (1/2)) := by sorry

theorem tradeoffs {d r s : ℕ} (hd : 10 ≤ d) (hk : r+s=d^2) :
    let f := Window.indexed d r s
    let k := (d:ℝ)^2
    k*d ≤ cost (classical _) f ∧ cost (classical _) f ≤ k*d+2*k+8*d ∧
    k-1 ≤ cost (standard _) f ∧ cost (standard _) f ≤ k+9*d ∧
    2*s+r*(d:ℝ)/2-1 ≤ cost (oneBatch _) f ∧ cost (oneBatch _) f ≤ 2*k+r*(d:ℝ)/2+8*d := by sorry

end WeakQueries
