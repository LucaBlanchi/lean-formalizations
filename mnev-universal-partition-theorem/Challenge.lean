module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fintype.Prod

@[expose] public noncomputable section

namespace Mnev
variable {N K E S I : Type}

def sgn (x : ℝ) : Ordering := if x < 0 then .lt else if x = 0 then .eq else .gt

def orient (p q r : ℝ × ℝ) : Ordering :=
  sgn ((q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1))

structure H where
  x : ℝ
  y : ℝ
  z : ℝ

def det (p q r : H) : ℝ :=
  p.x * (q.y*r.z - q.z*r.y) + p.y * (q.z*r.x - q.x*r.z) + p.z * (q.x*r.y - q.y*r.x)

def value (f : MvPolynomial N ℤ) (x : N → ℝ) : ℝ := MvPolynomial.eval₂ (Int.castRingHom ℝ) x f

/-- Normalized planar realizations, with the chosen positive basis. -/
def Realizes (a b c : E) (χ : E → E → E → Ordering) (p : E → ℝ × ℝ) :=
  p a = (0,0) ∧ p b = (1,0) ∧ p c = (0,1) ∧ ∀ i j k, orient (p i) (p j) (p k) = χ i j k

/-- All rank-three chirotope axioms are local on at most six labels.
We require the stronger, directly geometric form. -/
def LocalSix (χ : E → E → E → Ordering) :=
  ∀ s : Finset E, s.card ≤ 6 → ∃ p : E → ℝ × ℝ,
    ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, orient (p i) (p j) (p k) = χ i j k

def Unchanged (t : K → Fin 3 → E) (i j k : E) :=
  ∀ l, ¬∀ n, t l n = i ∨ t l n = j ∨ t l n = k

/-- Projective coordinate on the base in the normalized chart. -/
def abscissa (p : ℝ × ℝ) : ℝ := p.2 / (1 - p.1 - p.2)

def valid_readout (u : E) (r : N → Fin 4 → E) (p : E → ℝ × ℝ) :=
  0 < 1 - (p u).1 - (p u).2 ∧ 0 < abscissa (p u) ∧
  ∀ i j, 0 < 1 - (p (r i j)).1 - (p (r i j)).2

def decode (u : E) (r : N → Fin 4 → E) (p : E → ℝ × ℝ) (i : N) :=
  (abscissa (p (r i 0)) - abscissa (p (r i 1))) / abscissa (p u) -
    (abscissa (p (r i 2)) - abscissa (p (r i 3))) / abscissa (p u)

/-- One family of tables for all sign conditions. Impossible sign conditions
still define simple rank-three tables with acyclic local realizations. -/
def Partition (f : K → MvPolynomial N ℤ) (a b c u : E) (r : N → Fin 4 → E)
    (t : K → Fin 3 → E) (χ : (K → Ordering) → E → E → E → Ordering) :=
  Function.Injective (Function.uncurry t) ∧
  (∀ l n, t l n ≠ a ∧ t l n ≠ b ∧ t l n ≠ c) ∧
  (∀ σ, χ σ a b c = .gt) ∧
  (∀ σ i j, i ≠ j → χ σ i j a ≠ .eq ∨ χ σ i j b ≠ .eq ∨ χ σ i j c ≠ .eq) ∧
  (∀ σ, LocalSix (χ σ)) ∧
  (∀ σ l, χ σ (t l 0) (t l 1) (t l 2) = σ l) ∧
  (∀ σ τ i j k, Unchanged t i j k → χ σ i j k = χ τ i j k) ∧
  (∀ σ p, Realizes a b c (χ σ) p → valid_readout u r p ∧
    ∀ l, sgn (value (f l) (decode u r p)) = σ l) ∧
  ∀ x : N → ℝ, ∃ p, Realizes a b c (χ (fun l => sgn (value (f l) x))) p ∧ decode u r p = x

abbrev Seed (S : Type) := (S → ℝ) → Prop

def family (f : S → I → ℝ) : Seed S := fun g => ∃ i, g = fun s => f s i

def extend (B : Seed S) (z : S → ℝ) : Seed S := fun g => B g ∨ g = z

def agree (B : Seed S) (s t : S) := ∀ g, B g → g s = g t

/-- Rational formulas defined everywhere on the given family (no poles). -/
inductive Rat (B : Seed S) : (S → ℝ) → Prop
  | source {f} (h : B f) : Rat B f
  | one : Rat B (fun _ => 1)
  | add {f g} (h : Rat B f) (k : Rat B g) : Rat B (fun s => f s + g s)
  | sub {f g} (h : Rat B f) (k : Rat B g) : Rat B (fun s => f s - g s)
  | mul {f g} (h : Rat B f) (k : Rat B g) : Rat B (fun s => f s * g s)
  | div {f g} (h : Rat B f) (k : Rat B g) (e : ∀ s, g s ≠ 0) : Rat B (fun s => f s / g s)

/-- A finite intersection of open half-lines, with rational dependence
on the previously adjoined variables. -/
def AffineCuts (B : Seed S) (P : S → ℝ → Prop) : Prop :=
  ∃ (I : Type), Finite I ∧ ∃ α β : I → S → ℝ, (∀ i, Rat B (α i)) ∧ (∀ i, Rat B (β i)) ∧
    ∀ s t, P s t ↔ ∀ i, 0 < α i s + β i s * t

def IntervalStep (B : Seed S) (z : S → ℝ) : Prop :=
  AffineCuts B (fun s u => ∃ t, agree B s t ∧ z t = u)

/-- Successively adjoining scalar open-interval variables. No unrecorded
restrictions on a fibre are allowed by the equivalence in AffineCuts. -/
inductive Adds (B : Seed S) : Seed S → Prop
  | refl : Adds B B
  | step {C} {z : S → ℝ} (h : Adds B C) (k : IntervalStep C z) : Adds B (extend C z)

def charts (p : S → E → ℝ × ℝ) : Seed S :=
  fun g => ∃ i, g = (fun s => (p s i).1) ∨ g = (fun s => (p s i).2)

/-- A common sequence of open-interval projections and a global rational
change of coordinates in both directions. Points of S record realizations. -/
def Stable (f : K → MvPolynomial N ℤ) (a b c u : E) (r : N → Fin 4 → E)
    (χ : (K → Ordering) → E → E → E → Ordering) :=
  ∃ (S : Type) (p : S → E → ℝ × ℝ) (base : S → N → ℝ) (B : Seed S),
    Function.Surjective base ∧
    (∀ σ P, Realizes a b c (χ σ) P ↔ ∃ s, p s = P ∧ ∀ k, sgn (value (f k) (base s)) = σ k) ∧
    (∀ s, decode u r (p s) = base s) ∧
    Adds (family base) B ∧
    (∀ g, charts p g → Rat B g) ∧ (∀ g, B g → Rat (charts p) g)

/-- Integer polynomials in the ambient coordinate functions. -/
inductive Poly (B : Seed S) : (S → ℝ) → Prop
  | source {f} (h : B f) : Poly B f
  | one : Poly B (fun _ => 1)
  | add {f g} (h : Poly B f) (k : Poly B g) : Poly B (fun s => f s + g s)
  | sub {f g} (h : Poly B f) (k : Poly B g) : Poly B (fun s => f s - g s)
  | mul {f g} (h : Poly B f) (k : Poly B g) : Poly B (fun s => f s * g s)

/-- Finite unions and intersections of polynomial sign conditions, without
projections or quantification over any real parameters. -/
inductive Semi (B : Seed S) : (S → Prop) → Prop
  | sign {f} (h : Poly B f) (w : Ordering) : Semi B (fun s => sgn (f s) = w)
  | all {I : Type} [Finite I] {p : I → S → Prop} (h : ∀ i, Semi B (p i)) :
      Semi B (fun s => ∀ i, p i s)
  | any {I : Type} [Finite I] {p : I → S → Prop} (h : ∀ i, Semi B (p i)) :
      Semi B (fun s => ∃ i, p i s)
  | both {p q} (h : Semi B p) (k : Semi B q) : Semi B (fun s => p s ∧ q s)

abbrev Inputs (N I : Type) := (N → ℝ) × (I → ℝ)
abbrev Plane (E : Type) := E → ℝ × ℝ

def productSeed (N I E : Type) : Seed (Inputs N I × Plane E) :=
  fun g => family (fun u => u.1.1) g ∨ family (fun u => u.1.2) g ∨ charts Prod.snd g

/-- Rational inverse with a positive polynomial denominator for each
input and auxiliary coordinate. -/
def Fraction (F : S → Plane E) (g : S → ℝ) :=
  ∃ n d, Poly (charts id) n ∧ Poly (charts id) d ∧ ∀ s, 0 < d (F s) ∧ n (F s) = g s * d (F s)

variable [Fintype N] [Fintype E]

/-- A single analytic embedding with semialgebraic graph, and rational
inverse coordinates on its image, simultaneously for every sign stratum. -/
def Nash (f : K → MvPolynomial N ℤ) (a b c : E)
    (χ : (K → Ordering) → E → E → E → Ordering) :=
  ∃ (I : Type) (_ : Fintype I) (F : Inputs N I → Plane E),
    (∀ x, AnalyticAt ℝ F x) ∧ Topology.IsEmbedding F ∧
    (∀ x, Function.Injective (fderiv ℝ F x)) ∧
    Semi (productSeed N I E) (fun z => F z.1 = z.2) ∧
    (∀ i, Fraction F (fun x => x.1 i)) ∧ (∀ i, Fraction F (fun x => x.2 i)) ∧
    ∀ σ P, Realizes a b c (χ σ) P ↔ ∃ x, F x = P ∧ ∀ k, sgn (value (f k) x.1) = σ k

theorem universal_partition {N K : Type} [Fintype N] [Finite K] (f : K → MvPolynomial N ℤ) :
    ∃ (E : Type) (_ : Fintype E) (a b c u : E) (r : N → Fin 4 → E) (t : K → Fin 3 → E)
      (χ : (K → Ordering) → E → E → E → Ordering),
      Partition f a b c u r t χ ∧ Stable f a b c u r χ ∧ Nash f a b c χ := by
  sorry

theorem extra_collinearity (s : ℝ) :
    let D (g h : ℝ) := det ⟨-g-1,0,1⟩ ⟨0,g,g+s⟩ ⟨h*s,h,h+s⟩
    (∀ g h, D g h = s * (h-g-g^2)) ∧ D 3 19 = 7*s ∧ D 4 20 = 0 ∧ D 5 21 = -9*s := by
  sorry

end Mnev
