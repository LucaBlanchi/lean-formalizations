module

public import Mathlib.NumberTheory.Padics.RingHoms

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

noncomputable section

def residue4 : ℤ_[2] →+* R := PadicInt.toZModPow 2

def mass {G : Type*} (z : Formal ℤ_[2] G) := (z.map (fun v => ‖v.1‖)).sum

end

variable {m : ℕ}

def Matches (a b c u v w r s t : ZMod m) :=
  bit a = 1 ∧ bit b = 0 ∧ bit c = 1 ∧ bit s = 1 ∧
  b ≠ 0 ∧ b+b = 0 ∧ u = a+b ∧ v = b ∧ w = c+b ∧ r = b ∧ t = b ∧
  (s = a ∨ s = a+b) ∧ (s = c ∨ s = c+b)

/-- Exact mod-two minimum detected by the carry power in positive even degree for C₂. -/
theorem even_minimum (k : ℕ) : Minimum (2*(k+1)) (evenTest (m:=2) (k+1)) (2^(k+1)) := by
  sorry

/-- Exact mod-two minimum detected by the carry power followed by the parity class for C₂. -/
theorem odd_minimum (k : ℕ) : Minimum (2*k+1) (oddTest (m:=2) k) (2^k) := by
  sorry

/-- The mod-two minimum in odd degree at least three, for all positive multiples of four. -/
theorem lens_minimum [NeZero m] (hm : 4 ∣ m) (k : ℕ) :
    Minimum (2*(k+1)+1) (oddTest (m:=m) (k+1)) (3*2^k) := by
  sorry

/-- Integer cycles with odd evaluation after reduction, using the sum of absolute coefficients. -/
theorem integral_minimum (k : ℕ) :
    (∃ z : Formal ℤ F, Degree z (2*k+1) ∧ Closed z ∧ detected (Int.castRingHom R) k z ∧
       intMass z = 2^k) ∧
    ∀ z : Formal ℤ F, Degree z (2*k+1) → Closed z → detected (Int.castRingHom R) k z →
      2^k ≤ intMass z := by
  sorry

/-- The same minimum for cycles with 2-adic integer coefficients and the 2-adic mass. -/
theorem two_adic_minimum (k : ℕ) :
    (∃ z : Formal ℤ_[2] F, Degree z (2*k+1) ∧ Closed z ∧ detected residue4 k z ∧
       mass z = 2^k) ∧
    ∀ z : Formal ℤ_[2] F, Degree z (2*k+1) → Closed z → detected residue4 k z →
      2^k ≤ mass z := by
  sorry

/-- A strictly larger 2-adic lower bound for all positive multiples of eight. -/
theorem two_adic_lens_bound {m : ℕ} [NeZero m] (hm : 8 ∣ m) (k : ℕ) (z : Formal ℤ_[2] (ZMod m))
    (u : Degree z (2*(k+1)+1)) (h : Closed z) (v : detected residue4 (k+1) z) :
    2^(k+2) ≤ mass z := by
  sorry

/-- Already at precision four the cost, counted in half-units, gives the stronger bound. -/
theorem precision_bound [NeZero m] (hm : 8 ∣ m) (k : ℕ) (z : Weighted (ZMod m))
    (u : Uniform4 z (2*(k+1)+1)) (h : Cycle4 z)
    (d : eval (reduction z) (oddTest (k+1)) = 1) :
    8*2^k ≤ cost z := by
  sorry

/-- Up to order, any three detected mod-two words have the half-turn pattern. -/
theorem three_word_classification [NeZero m] (hm : 8 ∣ m) (a b c u v w r s t : ZMod m)
    (hz : Cycle [[a,b,c],[u,v,w],[r,s,t]])
    (e : eval [[a,b,c],[u,v,w],[r,s,t]] (oddTest 1) = 1) :
    Matches a b c u v w r s t ∨ Matches a b c r s t u v w ∨ Matches u v w r s t a b c := by
  sorry

end CyclicBar
