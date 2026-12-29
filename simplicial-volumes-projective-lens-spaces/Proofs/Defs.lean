module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace CyclicBar

abbrev F := ZMod 2
abbrev Word (G : Type*) := List G
abbrev Chain (G : Type*) := List (Word G)

section
variable {G : Type*}

/-- Evaluate a cochain on a finite list with coefficients one, including
possible repetitions. A repeated pair can be deleted without changing any
evaluation. -/
def eval (z : Chain G) (f : Word G → F) : F := (z.map f).sum

/-- All faces except deletion of the first letter. The recursion merges the
first two letters, then prefixes the first letter to the remaining faces. -/
def rest [Add G] (f : Word G → F) : Word G → F
  | [] => 0
  | [_] => f []
  | a :: b :: w => f ((a+b)::w) + rest (fun v => f (a::v)) (b::w)

/-- Evaluation of the full unnormalized bar boundary modulo two. -/
def delta [Add G] (f : Word G → F) (w : Word G) : F :=
  if w.isEmpty then 0 else f w.tail + rest f w

def Uniform (z : Chain G) (n : ℕ) := ∀ w ∈ z, w.length = n

def Cycle [Add G] (z : Chain G) : Prop := ∀ f : Word G → F, eval z (delta f) = 0

def bit {m : ℕ} (a : ZMod m) : F := a.val

def carry {m : ℕ} (a b : ZMod m) : F := if m ≤ a.val + b.val then 1 else 0

def letter {m : ℕ} : Word (ZMod m) → F
  | a :: _ => bit a
  | [] => 0

def prepend (c : G → G → F) (f : Word G → F) : Word G → F
  | a :: b :: w => c a b * f w
  | _ => 0

/-- The cocycle y^k x, with y the carry and x parity. -/
def oddTest {m : ℕ} : ℕ → Word (ZMod m) → F
  | 0 => letter
  | k+1 => prepend carry (oddTest k)

/-- The cocycle y^k. -/
def evenTest {m : ℕ} : ℕ → Word (ZMod m) → F
  | 0 => fun _ => 1
  | k+1 => prepend carry (evenTest k)

def Minimum [Add G] (n : ℕ) (f : Word G → F) (t : ℕ) : Prop :=
  (∃ z : Chain G, Uniform z n ∧ Cycle z ∧ eval z f = 1 ∧ z.length = t) ∧
  ∀ z : Chain G, Uniform z n → Cycle z → eval z f = 1 → t ≤ z.length

abbrev R := ZMod 4

abbrev Weighted (G : Type*) := List (R × Word G)

def eval4 (z : Weighted G) (f : Word G → R) : R :=
  (z.map (fun v => v.1 * f v.2)).sum

def alt [Add G] (f : Word G → R) : Word G → R
  | [] => 0
  | [_] => f []
  | a::b::w => f ((a+b)::w) - alt (fun v => f (a::v)) (b::w)

def delta4 [Add G] (f : Word G → R) (w : Word G) : R :=
  if w.isEmpty then 0 else f w.tail - alt f w

def Cycle4 [Add G] (z : Weighted G) := ∀ f : Word G → R, eval4 z (delta4 f) = 0

def Uniform4 (z : Weighted G) (n : ℕ) := ∀ v ∈ z, v.2.length = n

def units (z : Weighted G) := z.filter (fun v => v.1 == 1 || v.1 == 3)
def twos (z : Weighted G) := z.filter (fun v => v.1 == 2)

def reduction (z : Weighted G) := (units z).map Prod.snd

/-- Twice the best possible 2-adic cost compatible with these residues. -/
def cost (z : Weighted G) := 2*(units z).length + (twos z).length

variable {A : Type*}

abbrev Formal (A G : Type*) := List (A × Word G)

def integerRest [Add G] (f : Word G → ℤ) : Word G → ℤ
  | [] => 0
  | [_] => f []
  | a::b::w => f ((a+b)::w) - integerRest (fun v => f (a::v)) (b::w)

def integerDelta [Add G] (f : Word G → ℤ) (w : Word G) : ℤ :=
  if w.isEmpty then 0 else f w.tail - integerRest f w

/-- All signed faces cancel, tested on arbitrary integer-valued cochains.
Indicators of individual words in particular occur among these tests. -/
def Closed [Add G] [Ring A] (z : Formal A G) :=
  ∀ f : Word G → ℤ, (z.map (fun v => v.1 * (integerDelta f v.2 : A))).sum = 0

def Degree (z : Formal A G) (n : ℕ) := ∀ v ∈ z, v.2.length = n

def read4 [Ring A] (φ : A →+* R) (z : Formal A G) : Weighted G :=
  z.map (fun v => (φ v.1, v.2))

def detected [Ring A] {m : ℕ} (φ : A →+* R) (k : ℕ) (z : Formal A (ZMod m)) :=
  eval (reduction (read4 φ z)) (oddTest k) = 1

def intMass (z : Formal ℤ G) := (z.map (fun v => v.1.natAbs)).sum

end

end CyclicBar
