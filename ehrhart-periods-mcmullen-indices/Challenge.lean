module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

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

namespace EhrhartCaps
variable {ι : Type}

def Grid (x : ι → ℝ) : Prop := ∀ i, ∃ z : ℤ, x i = z

def points (P : Set (ι → ℝ)) (n : ℕ) : Set (ι → ℝ) :=
  {x | Grid x ∧ ∃ y ∈ P, (n:ℝ) • y = x}

noncomputable def L (P : Set (ι → ℝ)) (n : ℕ) : ℚ := (points P n).ncard

/-- The generating points lie in the grid scaled down by D. -/
def Polytope (P : Set (ι → ℝ)) (D : ℕ) : Prop :=
  ∃ V : Finset (ι → ℝ), P = convexHull ℝ (V : Set (ι → ℝ)) ∧ ∀ x ∈ V, Grid ((D:ℝ) • x)

end EhrhartCaps

namespace EhrhartCaps

/-- All indices below the dimension are prescribed. The top coefficient is constant. -/
def Profile {d : ℕ} (p : ℕ → ℕ) (P : Set (Fin d → ℝ)) : Prop :=
  ∃ c : ℕ → ℕ → ℚ,
    (∀ n, L P n = ∑ i ∈ Finset.range (d+1), c i n * (n:ℚ)^i) ∧
    (∀ n, c d n = c d 0) ∧
    ∀ i < d, ∀ k, (∀ n, c i (n+k) = c i n) ↔ p i ∣ k

def Formula {d : ℕ} (p : ℕ → ℕ) (P : Set (Fin d → ℝ)) (m : ℕ) : Prop :=
  ∃ Q : Polynomial ℚ, Q.natDegree ≤ d ∧ ∀ n : ℕ,
    L P n = Q.eval (n:ℚ) - m * ∑ i ∈ Finset.range d, (n:ℚ)^i * Int.fract ((n:ℚ)/(p i))

end EhrhartCaps

namespace EhrhartCaps
variable {ι : Type}

/-- Affine dimension, used only for nonempty faces. -/
noncomputable def dim (F : Set (ι → ℝ)) :=
  Module.finrank ℝ (affineSpan ℝ F).direction

def Face (P F : Set (ι → ℝ)) : Prop :=
  F.Nonempty ∧ Convex ℝ F ∧ IsExtreme ℝ P F

def Meets (F : Set (ι → ℝ)) (n : ℕ) : Prop :=
  ∃ x ∈ affineSpan ℝ F, Grid ((n:ℝ) • x)

/-- Exact McMullen indices, including all positive multiples as admissible dilations. -/
def Indices [Fintype ι] (m : ℕ → ℕ) (P : Set (ι → ℝ)) : Prop :=
  ∀ j ≤ Fintype.card ι, ∀ n : ℕ, 0 < n → (
    (∀ F, Face P F → dim F = j → Meets F n) ↔ m j ∣ n)

end EhrhartCaps

namespace EhrhartCaps
open Finset
variable {d D : ℕ} {p : ℕ → ℕ} {P : Set (Fin d → ℝ)}

theorem period_cap {a i : ℕ} (ha : 0 < a) (hi : i < d) :
    Isolate a d i (fun n => -((n:ℚ)^i * Int.fract ((n:ℚ)/(a+1)))) := by sorry

theorem cancelled_cap {a i : ℕ} (ha : 0 < a) (hi : i + 2 ≤ d) :
    Isolate a d i 0 := by sorry

theorem rational_ehrhart (r : ℕ) (h : Polytope P D) :
    IsPolynomial (fun n => L P (n*D+r)) := by sorry

theorem period_and_index_sequences {m : ℕ → ℕ} (hd : 0 < d)
    (hp : ∀ i < d, 0 < p i) (hm : ∀ i < d, 0 < m i) (ht : m d = 1)
    (hc : ∀ i < d, m (i+1) ∣ m i) (hpm : ∀ i < d, p i ∣ m i)
    (he : p (d-1) = m (d-1)) (s : Bool) :
    ∃ P : Set (Fin d → ℝ), (interior P).Nonempty ∧
      (s = true → ∀ x ∈ P, -x ∈ P) ∧ Formula p P (if s then 2 else 1) ∧
      Profile p P ∧ Polytope P (m 0) ∧ Indices m P := by sorry

theorem optimal_denominator (hd : 0 < d) (hp : ∀ i < d, 0 < p i) (s : Bool) :
    ∃ P : Set (Fin d → ℝ), (interior P).Nonempty ∧
      (s = true → ∀ x ∈ P, -x ∈ P) ∧ Formula p P (if s then 2 else 1) ∧
      Profile p P ∧ Polytope P ((range d).lcm p) ∧
      Indices (fun i => ((range d).filter (i ≤ ·)).lcm p) P := by sorry

theorem denominator_bound (h : Profile p P) (hP : Polytope P D) (hD : 0 < D)
    (hp : ∀ i < d, 0 < p i) : (range d).lcm p ∣ D := by sorry

theorem all_multiples (hd : 2 ≤ d) (hp : ∀ i < d, 0 < p i) (s : Bool)
    (hD : 0 < D) (hq : (range d).lcm p ∣ D) :
    ∃ P : Set (Fin d → ℝ), (interior P).Nonempty ∧
      (s = true → ∀ x ∈ P, -x ∈ P) ∧ Formula p P (if s then 2 else 1) ∧
      Profile p P ∧ Polytope P D ∧
      Indices (fun i => if i = 0 then D else ((range d).filter (i ≤ ·)).lcm p) P ∧
      ∀ N : ℕ, 0 < N → Polytope P N → D ∣ N := by sorry

/-- Least positive period of each coefficient, including the leading one. -/
def FirstPeriods {d : ℕ} (p : ℕ → ℕ) (P : Set (Fin d → ℝ)) : Prop :=
  ∃ c : ℕ → ℕ → ℚ,
    (∀ n, L P n = ∑ i ∈ Finset.range (d+1), c i n * (n:ℚ)^i) ∧
    ∀ i ≤ d, IsLeast {k : ℕ | 0 < k ∧ ∀ n, c i (n+k) = c i n} (p i)

/-- Least common positive scale for the affine spans of the faces of each dimension. -/
def FirstIndices {d : ℕ} (m : ℕ → ℕ) (P : Set (Fin d → ℝ)) : Prop :=
  ∀ j ≤ d, IsLeast {k : ℕ | 0 < k ∧ ∀ F, Face P F → dim F = j → Meets F k} (m j)

theorem classification {m : ℕ → ℕ} (hd : 0 < d)
    (hp : ∀ i ≤ d, 0 < p i) (hm : ∀ i ≤ d, 0 < m i) (s : Bool) :
    (∃ (P : Set (Fin d → ℝ)) (D : ℕ), 0 < D ∧ Polytope P D ∧ (interior P).Nonempty ∧
      (s = true → ∀ x ∈ P, -x ∈ P) ∧ FirstPeriods p P ∧ FirstIndices m P) ↔
    p d = 1 ∧ m d = 1 ∧ (∀ i < d, m (i+1) ∣ m i) ∧ (∀ i < d, p i ∣ m i) ∧
      p (d-1) = m (d-1) := by sorry

theorem simultaneous_lower {m : ℕ → ℕ} (hP : Polytope P D) (hD : 0 < D)
    (hi : (interior P).Nonempty) (fp : FirstPeriods p P) (fi : FirstIndices m P)
    (k : ℕ) (hk : k ≤ d) : ((range (d+1)).filter (k ≤ ·)).lcm p ∣ m k := by sorry

end EhrhartCaps
