module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Range

/-! Exact slice counts for the caps in §§2–4.
The parameter `a` is one less than the desired period. -/

@[expose] public section

namespace EhrhartCaps
open Finset

/-- Transverse cones in §3. Extension adds a nonnegative coordinate of weight 1 or a. -/
inductive Cone
  | ray | A | B | C | D
  | extend (heavy : Bool) (base : Cone)

def Cone.rank : Cone → ℕ
  | .ray => 1
  | .extend _ c => c.rank + 1
  | _ => 2

def weight (a : ℕ) (heavy : Bool) := if heavy then a else 1

/-- Number of lattice points at depth h, by the interval descriptions and a sum over
the last coordinate. -/
def Cone.slice (a : ℕ) : Cone → ℕ → ℕ
  | .ray, _ => 1
  | .A, h => h + 1
  | .B, h => h / a + 1
  | .C, h => h + 1 + 2 * (h / a)
  | .D, h => 2 * h + 1 + 2 * (h / a)
  | .extend heavy c, h =>
    ∑ t ∈ range (h / weight a heavy + 1), c.slice a (h - weight a heavy * t)

structure Cap where
  degree : ℕ
  cone : Cone

/-- Count by slicing at h = n - (a+1)z, extending the sum to n=0. -/
def Cap.count (a : ℕ) (c : Cap) (n : ℕ) : ℚ :=
  ∑ h ∈ range (a^2*n + 1), if h % (a+1) = n % (a+1)
    then (c.cone.slice a h : ℚ) * ((n : ℚ) + 2*h + 1)^c.degree else 0

def IsPolynomial (f : ℕ → ℚ) : Prop :=
  ∃ P : Polynomial ℚ, ∀ n : ℕ, f n = P.eval (n : ℚ)

def total (a : ℕ) (caps : List Cap) (n : ℕ) : ℚ :=
  (caps.map fun c => c.count a n).sum

def Isolate (a d i : ℕ) (f : ℕ → ℚ) : Prop :=
  ∃ caps : List Cap,
    (∀ c ∈ caps, c.degree + c.cone.rank = d ∧ c.degree ≤ i) ∧
    (∃ c ∈ caps, c.degree = i) ∧ IsPolynomial (total a caps - f)

end EhrhartCaps
