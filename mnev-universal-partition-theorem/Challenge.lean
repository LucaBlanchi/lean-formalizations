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

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Size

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

/-- Linear map on homogeneous representatives with columns p,q,r. -/
def transform (p q r x : H) : H :=
  ⟨p.x*x.x + q.x*x.y + r.x*x.z,p.y*x.x + q.y*x.y + r.y*x.z,p.z*x.x + q.z*x.y + r.z*x.z⟩

/-- Intersection certificate in the translated chart of Section 2.
The formulas describe all homogeneous solutions, including the zero
vector. The displayed representatives themselves are nonzero. -/
def Incidences (s g h : ℝ) :=
  let A : H := ⟨0,1,1⟩
  let B : H := ⟨s,1,1⟩
  let L (x : ℝ) : H := ⟨x,0,1⟩
  let C : H := ⟨0,g,g+s⟩
  let D : H := ⟨h*s,h,h+s⟩
  C.y ≠ 0 ∧ D.y ≠ 0 ∧
  (∀ X, det A (L 0) X = 0 ∧ det B (L (-g)) X = 0 ↔
    ∃ t : ℝ, X.x = t*C.x ∧ X.y = t*C.y ∧ X.z = t*C.z) ∧
  (∀ X, det A (L h) X = 0 ∧ det B (L 0) X = 0 ↔
    ∃ t : ℝ, X.x = t*D.x ∧ X.y = t*D.y ∧ X.z = t*D.z) ∧
  (∀ x, det (L x) C D = 0 ↔ x = -g*h/(h-g)) ∧
  (∀ p q r, det p q r ≠ 0 →
    (det (transform p q r (L (-g-1))) (transform p q r C) (transform p q r D) = 0 ↔
      h = g + g^2))

/-- Straight-line computation over integer polynomials. Previously computed
registers remain available for arbitrary reuse. A literal costs its binary
length plus a sign bit. The input and output lists are charged separately. -/
inductive StraightLine (N : Type) : Set (MvPolynomial N ℤ) → ℕ → Prop
  | start : StraightLine N (Set.range MvPolynomial.X) 0
  | literal {S l} (h : StraightLine N S l) (n : ℤ) :
      StraightLine N (insert (MvPolynomial.C n) S) (l + n.natAbs.size + 1)
  | add {S l p q} (h : StraightLine N S l) (hp : p ∈ S) (hq : q ∈ S) :
      StraightLine N (insert (p + q) S) (l + 1)
  | sub {S l p q} (h : StraightLine N S l) (hp : p ∈ S) (hq : q ∈ S) :
      StraightLine N (insert (p - q) S) (l + 1)
  | mul {S l p q} (h : StraightLine N S l) (hp : p ∈ S) (hq : q ∈ S) :
      StraightLine N (insert (p * q) S) (l + 1)

def Computes (f : K → MvPolynomial N ℤ) (l : ℕ) :=
  ∃ S, StraightLine N S l ∧ ∀ k, f k ∈ S

/-- Labels and ordered table entries for one sign pattern. The same label
set meets the estimate for every straight-line description of the family. -/
def SizeBound [Fintype N] (f : K → MvPolynomial N ℤ) (E : Type) [Fintype E] :=
  ∀ l, Computes f l →
    let B := 127 + 100 * Fintype.card N + 79 * Nat.card K + 300 * l
    Fintype.card E ≤ B ∧ Fintype.card (E × E × E) ≤ B^3 ∧
    ∀ i : ℕ, i < Fintype.card E → i.size ≤ 9 + (Fintype.card N + Nat.card K + l + 1).size

/-- Normalized planar realizations, with the chosen positive basis. -/
def Realizes (a b c : E) (χ : E → E → E → Ordering) (p : E → ℝ × ℝ) :=
  p a = (0,0) ∧ p b = (1,0) ∧ p c = (0,1) ∧ ∀ i j k, orient (p i) (p j) (p k) = χ i j k

/-- All rank-three chirotope axioms are local on at most six labels.
We require the stronger, directly geometric form. -/
def LocalSix (χ : E → E → E → Ordering) :=
  ∀ s : Finset E, s.card ≤ 6 → ∃ p : E → ℝ × ℝ,
    ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, orient (p i) (p j) (p k) = χ i j k

/-- The product of two signs is nonnegative. -/
def CompatibleSigns (s t : Ordering) : Prop := s = .eq ∨ t = .eq ∨ s = t

/-- Rank-three chirotope axioms (full six-entry exchange), simplicity and
acyclicity. The last condition rules out positive fundamental circuits:
in a positive basis at least one of the three substitution minors is
positive, even if some of the other minors vanish. -/
structure SimpleAcyclic (χ : E → E → E → Ordering) : Prop where
  nonzero : ∃ a b c, χ a b c = .gt
  cyclic : ∀ a b c, χ a b c = χ b c a
  reverse : ∀ a b c, χ a b c = (χ b a c).swap
  repeated : ∀ a b, χ a a b = .eq
  exchange : ∀ x y z a b c,
    CompatibleSigns (χ a y z) (χ x b c) →
    CompatibleSigns (χ b y z) (χ a x c) →
    CompatibleSigns (χ c y z) (χ a b x) →
    CompatibleSigns (χ x y z) (χ a b c)
  simple : ∀ i j, i ≠ j → ∃ k, χ i j k ≠ .eq
  acyclic : ∀ x a b c, χ a b c = .gt →
    χ x b c = .gt ∨ χ a x c = .gt ∨ χ a b x = .gt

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

/-- Ordinary planar realizability without fixing any coordinates.
In particular an empty stratum gives a nonrealizable table. -/
def Feasible (f : K → MvPolynomial N ℤ)
    (χ : (K → Ordering) → E → E → E → Ordering) :=
  ∀ σ, (∃ p : E → ℝ × ℝ, ∀ i j k, orient (p i) (p j) (p k) = χ σ i j k) ↔
    ∃ x, ∀ l, sgn (value (f l) x) = σ l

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

/-- Simultaneous stable projections. At each step the old coordinates
are retained and the new scalar satisfies exactly the displayed system
of strict affine inequalities with integer polynomial coefficients.
The projection must map each new stratum onto its predecessor. -/
inductive Projections (X : K → Set (N → ℝ)) : {I : Type} → (K → Set (I → ℝ)) → Prop
  | start : Projections X X
  | step {I J : Type} [Finite J] {Y : K → Set (I → ℝ)}
      (h : Projections X Y) (a b : J → (I → ℝ) → ℝ)
      (pa : ∀ j, Poly (family id) (a j)) (pb : ∀ j, Poly (family id) (b j))
      (onto : ∀ k, ∀ x ∈ Y k, ∃ t, ∀ j, 0 < a j x + b j x * t) :
      Projections X (I := Option I) (fun k z =>
        (fun i => z (some i)) ∈ Y k ∧
        ∀ j, 0 < a j (fun i => z (some i)) + b j (fun i => z (some i)) * z none)

/-- A rational homeomorphism of the two unions after a common sequence
of stable projections. All individual strata correspond under it. -/
def StableEquivalence (f : K → MvPolynomial N ℤ) (a b c : E)
    (χ : (K → Ordering) → E → E → E → Ordering) :=
  ∃ (I : Type) (_ : Fintype I) (Y : (K → Ordering) → Set (I → ℝ)),
    Projections (fun σ x => ∀ k, sgn (value (f k) x) = σ k) Y ∧
    ∃ e : (⋃ σ, Y σ) ≃ₜ (⋃ σ, {p | Realizes a b c (χ σ) p}),
      (∀ σ x, x.val ∈ Y σ ↔ Realizes a b c (χ σ) (e x).val) ∧
      (∀ g, charts (fun x => (e x).val) g → Rat (family Subtype.val) g) ∧
      ∀ i, Rat (charts Subtype.val) (fun p => (e.symm p).val i)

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

inductive Side | A | B | C | D
  deriving DecidableEq

end Mnev

namespace Mnev.Table
open Side
variable {X K : Type}

/-- Description of a directed segment in a four-point block.
For a vertical segment store the sign of the height difference.
For a sloping segment store the direction in x and the base position
of its slope. A comparison can replace equality at that position. -/
inductive Edge (X K : Type)
  | vertical (dz : Ordering)
  | slope (dx : Ordering) (position : X) (probe : Option K)

/-- Each off-base label stores a level, a corner and a constant number
of direction and orientation entries indexed by the four corners. -/
structure Vertex (X K : Type) where
  rank : ℕ
  side : Side
  edge : Side → Edge X K
  inner : Side → Side → Ordering

abbrev Code (X K : Type) := Option X ⊕ Vertex X K

def act : Ordering → Ordering → Ordering
  | .lt, s => s.swap
  | .eq, _ => .eq
  | .gt, s => s

def axial (v : Vertex X K) : Bool := v.side == A || v.side == B

/-- Sign of the first x coordinate minus the second for increasing levels. -/
def apart (p q : Vertex X K) : Ordering :=
  if axial p then if axial q then .eq else .lt else .gt

def paired (p q r : Vertex X K) : Ordering :=
  match p.edge q.side with
  | .vertical dz => act dz (if p.rank < r.rank then (apart p r).swap else apart r p)
  | .slope dx _ _ => if p.rank < r.rank then dx else dx.swap

def ordered (p q r : Vertex X K) : Ordering :=
  if axial p then if axial q then if axial r then .eq else .lt else .gt else .lt

def off (p q r : Vertex X K) : Ordering :=
  if p.rank = q.rank then
    if q.rank = r.rank then p.inner q.side r.side else paired p q r
  else if q.rank = r.rank then paired q r p
  else if r.rank = p.rank then paired r p q
  else if p.rank < q.rank then
    if q.rank < r.rank then ordered p q r
    else if r.rank < p.rank then ordered r p q else (ordered p r q).swap
  else if r.rank < q.rank then (ordered r q p).swap
  else if r.rank < p.rank then ordered q r p else (ordered q p r).swap

variable [LinearOrder X]

def compareBase (x y : X) : Ordering :=
  if x < y then .lt else if x = y then .eq else .gt

def hit (σ : K → Ordering) (i : X) (k : Option K) (j : X) : Ordering :=
  if i = j then match k with
    | none => .eq
    | some l => (σ l).swap
  else compareBase i j

def cross (σ : K → Ordering) (b : Option X) : Edge X K → Ordering
  | .vertical dz => if b.isSome then dz else .eq
  | .slope dx i k => match b with
    | none => dx.swap
    | some j => act dx (hit σ i k j)

def one (σ : K → Ordering) (b : Option X) (p q : Vertex X K) : Ordering :=
  if p.rank = q.rank then cross σ b (p.edge q.side)
  else if p.rank < q.rank then if b.isSome then .lt else apart p q
  else if b.isSome then .gt else (apart q p).swap

def two : Option X → Option X → Ordering
  | none, none => .eq
  | none, some _ => .lt
  | some _, none => .gt
  | some i, some j => compareBase j i

/-- One table entry, by a bounded decision tree on three records and
at most one lookup in the prescribed signs. No real inputs. -/
def lookup (σ : K → Ordering) : Code X K → Code X K → Code X K → Ordering
  | .inl _, .inl _, .inl _ => .eq
  | .inl i, .inl j, .inr _ => two j i
  | .inl i, .inr _, .inl k => two i k
  | .inr _, .inl j, .inl k => two k j
  | .inl i, .inr j, .inr k => one σ i j k
  | .inr i, .inl j, .inr k => one σ j k i
  | .inr i, .inr j, .inl k => one σ k i j
  | .inr i, .inr j, .inr k => off i j k

end Mnev.Table

namespace Mnev

/-- A common table of bounded records indexed by the labels, after
numbering the labels, base positions and input signs by finite ordinals.
All three indices address fixed-width records independently of σ. -/
def Encoded {K E : Type} [Fintype E] (χ : (K → Ordering) → E → E → E → Ordering) :=
  ∃ (m n : ℕ) (labels : E ≃ Fin (Fintype.card E)) (outputs : K ≃ Fin m)
      (code : Fin (Fintype.card E) → Table.Code (Fin n) (Fin m)),
    m ≤ Fintype.card E ∧ n ≤ Fintype.card E ∧
    (∀ i v, code i = .inr v → v.rank < Fintype.card E) ∧
    ∀ σ i j k, χ σ i j k = Table.lookup (σ ∘ outputs.symm)
      (code (labels i)) (code (labels j)) (code (labels k))

end Mnev

namespace Mnev

/-- Theorem 1 and quantitative bounds for division-free straight-line inputs.
The same records, labels, basis and sign tables serve all sign vectors. -/
theorem universal_partition {N K : Type} [Fintype N] [Finite K] (f : K → MvPolynomial N ℤ) :
    ∃ (E : Type) (_ : Fintype E) (a b c u : E) (r : N → Fin 4 → E) (t : K → Fin 3 → E)
      (χ : (K → Ordering) → E → E → E → Ordering),
      Partition f a b c u r t χ ∧ (∀ σ, SimpleAcyclic (χ σ)) ∧ Feasible f χ ∧
      Stable f a b c u r χ ∧ StableEquivalence f a b c χ ∧ Nash f a b c χ ∧
      (∃ l, Computes f l) ∧ SizeBound f E ∧ Encoded χ := by
  sorry

/-- Section 2. Intersections, projective invariance and the three examples
on the line x₂ = x₁ + 17, where both input differences are fixed. -/
theorem extra_collinearity (s : ℝ) :
    let D (g h : ℝ) := det ⟨-g-1,0,1⟩ ⟨0,g,g+s⟩ ⟨h*s,h,h+s⟩
    (∀ g h, D g h = s * (h-g-g^2)) ∧ D 3 19 = 7*s ∧ D 4 20 = 0 ∧ D 5 21 = -9*s ∧
    (∀ x : ℝ, x - (x+17) = -17 ∧ x+1 - (x+17) = -16) ∧
    (s ≠ 0 → sgn (D 3 19) ≠ .eq ∧ sgn (D 3 19) = (sgn (D 5 21)).swap ∧
      ∀ g h, 0 < g → g < h → Incidences s g h) := by
  sorry

end Mnev
