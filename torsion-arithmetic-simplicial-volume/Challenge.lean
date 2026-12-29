module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Geometry.Convex.ConvexSpace.Topology

@[expose] public section
open Matrix Convexity
namespace BoundaryMinors

section
variable {n : ℕ}

/-- An elementary contribution has at most one positive and one negative unit. -/
def Atom (v : Fin n → ℤ) := (∀ j, |v j| ≤ 1) ∧
  (∀ i j, v i = 1 → v j = 1 → i = j) ∧
  (∀ i j, v i = -1 → v j = -1 → i = j)


end

section
variable {F I : Type*} [Fintype F] [DecidableEq F] {n P J : ℕ}

def dot (i : Option F) (j : F) : ℤ := if i = some j then 1 else 0

/-- Boundary matrix, with one ROW per simplex. Pair up the positive and
negative faces in any order, leaving the last negative slot empty if needed.
All slots can contain repeated faces, including pairs with equal endpoints. -/
def Boundary (P J : ℕ) (B : Matrix I F ℤ) :=
  ∃ (a : I → Fin P → F) (b : I → Fin P → Option F),
    (∀ i j, J ≠ 0 → ((b i j).isSome ↔ j.val < J)) ∧
    ∀ i f, B i f = ∑ j, (dot (some (a i j)) f - dot (b i j) f)

/-- A coloring groups face coordinates. A discarded face has color none. -/
def paint (c : F → Option (Fin n)) : Matrix F (Fin n) ℤ :=
  Matrix.of (fun f => dot (c f))

def Good (J : ℕ) (c : F → Option (Fin n)) := J = 0 ∨ ∀ f, (c f).isSome

def minor (B : Matrix I F ℤ) (s : Fin n → I) (c : F → Option (Fin n)) :=
  (B * paint c).submatrix s id


end

section
def D (P J n : ℕ) : ℤ := (P : ℤ)^n - (J : ℤ)^n


end

section
variable {F X : Type*} {I : Type} [Fintype I] {A : Type*} [Ring A]

def Cycle (B : Matrix X F ℤ) (s : I → X) (x : I → A) :=
  ∀ f, ∑ i, x i * (B (s i) f : A) = 0

def Fundamental (B : Matrix X F ℤ) (w : X → ℤ) (s : I → X) (x : I → A) :=
  Cycle B s x ∧ ∑ i, x i * (w (s i) : A) = 1

/-- Least size of a finite family representing the orientation, with
duplicate simplices permitted. For minima all zero terms can be omitted. -/
def Least (B : Matrix X F ℤ) (w : X → ℤ) (A : Type) [Ring A] (N : ℕ) :=
  (∃ (s : Fin N → X) (x : Fin N → A), Fundamental B w s x) ∧
  ∀ {I : Type} [Fintype I] (s : I → X) (x : I → A), Fundamental B w s x → N ≤ Fintype.card I

def Lower (B : Matrix X F ℤ) (w : X → ℤ) (A : Type) [Ring A] [Norm A] (c : ℝ) :=
  ∀ {I : Type} [Fintype I] (s : I → X) (x : I → A), Fundamental B w s x → c ≤ ∑ i, ‖x i‖

def Optimum (B : Matrix X F ℤ) (w : X → ℤ) (A : Type) [Ring A] [Norm A] (c : ℝ) :=
  Lower B w A c ∧ ∃ (I : Type) (_inst : Fintype I) (s : I → X) (x : I → A),
    Fundamental B w s x ∧ ∑ i, ‖x i‖ = c
end

section
variable {F X : Type*} [DecidableEq F]

/-- Number of even-indexed facets. -/
def slots (n : ℕ) := n/2 + 1

/-- In even dimension the last positive face has no negative partner. -/
def pairs (n : ℕ) := if n%2 = 0 then n/2 else 0

def threshold (n s : ℕ) : ℤ :=
  if n%2 = 0 then (slots n:ℤ)^s - (n/2:ℕ)^s else (slots n:ℤ)^s

/-- Only indices 0 through n are used. -/
def alternating (n : ℕ) (f : X → ℕ → F) : Matrix X F ℤ :=
  Matrix.of (fun x y => ∑ i ∈ Finset.range (n+1), (-1:ℤ)^i * dot (some (f x i)) y)


end

section
noncomputable section

/-- All continuous maps with domain the standard n-simplex. -/
abbrev Simplex (X : Type*) [TopologicalSpace X] (n : ℕ) :=
  C(StdSimplex ℝ (Fin (n+1)), X)

variable {X : Type*} [TopologicalSpace X] {n p V N k : ℕ} [hp : Fact p.Prime]

def face (σ : Simplex X (n+1)) (i : ℕ) : Simplex X n :=
  let v : Fin (n+2) := if h : i < n+2 then ⟨i,h⟩ else 0
  ⟨fun y => σ (y.map v.succAbove), σ.continuous.comp (StdSimplex.continuous_map ℝ v.succAbove)⟩

open scoped Classical in
def boundary (X : Type*) [TopologicalSpace X] (n : ℕ) :
    Matrix (Simplex X (n+1)) (Simplex X n) ℤ :=
  alternating (n+1) face


end
end

/-- An elementary incidence matrix has determinant of absolute value at most one. -/
theorem unit_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (h : ∀ i, Atom (M i)) :
    |M.det| ≤ 1 := by
  sorry

/-- Improved determinant bound on every admissible collapsed minor. -/
theorem minor_bound {F I : Type*} [Fintype F] [DecidableEq F] {n P J : ℕ}
    (hn : 0 < n) (l : J ≤ P)
    (B : Matrix I F ℤ) (h : Boundary P J B)
    (s : Fin n → I) (c : F → Option (Fin n)) (g : Good J c) :
    |(minor B s c).det| ≤ (P : ℤ)^n - (J : ℤ)^n := by
  sorry

/-- Divisibility at sufficient precision gives an integral cycle agreeing modulo p. -/
theorem lift_mod_prime {F I : Type*} [DecidableEq F] {p P J k : ℕ}
    [Fintype I] (hp : p.Prime) (l : J < P) (h : 2 ≤ P)
    (B : Matrix I F ℤ) (e : Boundary P J B)
    (large : D P J (Fintype.card I) < (p:ℤ)^k)
    (x : I → ℤ) (hx : ∀ i, (p:ℤ)^k ∣ (x ᵥ* B) i) :
    ∃ y : I → ℤ, y ᵥ* B = 0 ∧ ∀ i, (p:ℤ) ∣ y i - x i := by
  sorry

/-- The face-count assumptions hold for arbitrary alternating boundaries. -/
theorem alternating_structure {F X : Type*} [DecidableEq F] (n : ℕ) (f : X → ℕ → F) :
    Boundary (slots n) (pairs n) (alternating n f) := by
  sorry

/-- The two prime thresholds on all continuous singular simplices with a specified degree test. -/
theorem singular_thresholds {X : Type*} [TopologicalSpace X] {n p V N : ℕ} [Fact p.Prime]
    (dim : 2 ≤ n+1) (w : Simplex X (n+1) → ℤ)
    (e : Least (boundary X n) w (ZMod p) N) (v : Least (boundary X n) w ℚ V) :
    (threshold (n+1) (V-1) < (p:ℤ) →
      V ≤ N ∧ Lower (boundary X n) w ℤ_[p] (V:ℝ) ∧ Lower (boundary X n) w ℚ_[p] (V:ℝ)) ∧
    (threshold (n+1) N < (p:ℤ) →
      V ≤ N ∧ Optimum (boundary X n) w ℤ_[p] (N:ℝ) ∧ Optimum (boundary X n) w ℚ_[p] (N:ℝ)) := by
  sorry

/-- At arbitrary primes, either the modular size lifts or both costs have the stated gap under the indicated hypotheses. -/
theorem singular_gap {X : Type*} [TopologicalSpace X] {n p N k : ℕ} [Fact p.Prime]
    (dim : 2 ≤ n+1) (w : Simplex X (n+1) → ℤ)
    (e : Least (boundary X n) w (ZMod p) N) (t : threshold (n+1) N < (p:ℤ)^(k+1)) :
    (∃ (I : Type) (_inst : Fintype I) (s : I → Simplex X (n+1)) (x : I → ℤ_[p]),
      Fintype.card I = N ∧ Fundamental (boundary X n) w s x) ∨
    (Lower (boundary X n) w ℤ_[p] (N+(p:ℝ)^(-(k:ℤ))) ∧
      (N+(p:ℝ)^(-(k:ℤ)) ≤ p → Lower (boundary X n) w ℚ_[p] (N+(p:ℝ)^(-(k:ℤ))))) := by
  sorry

end BoundaryMinors
