module

public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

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



noncomputable section
namespace Geo
open Convexity Finset Real
open scoped Classical unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {m n : ℕ} {U : Set X} {A : Type} [CommRing A]
  {N r : ℕ} [NeZero r]

abbrev Body (m : ℕ) := StdSimplex ℝ (Fin m)
abbrev Sing (X : Type) [TopologicalSpace X] (m : ℕ) := C(Body m,X)
abbrev Sc (A : Type) [CommRing A] (X : Type) [TopologicalSpace X] (m : ℕ) := Sing X m →₀ A

def reindex (f : Fin m → Fin n) : C(Body m,Body n) :=
  ⟨StdSimplex.map f,StdSimplex.continuous_map _ _⟩

def face (j : Fin (m+1)) (x : Sing X (m+1)) : Sing X m := x.comp (reindex j.succAbove)

def cell (x : Sing X m) : Sc A X m := Finsupp.single x 1

abbrev applyCell {M : Type} [AddCommGroup M] [Module A M] (f : Sing X m → M) :
    Sc A X m →ₗ[A] M := Finsupp.linearCombination A f

def bd : Sc A X (m+1) →ₗ[A] Sc A X m :=
  applyCell fun x => ∑ i, (-1:A)^i.val • cell (face i x)

def Cycle : {m : ℕ} → Sc A X m → Prop := fun {m} c => match m,c with
  | 0,_ => True
  | _+1,c => bd c = 0

abbrev run : Sing X m ≃ C(Body m,X) := Equiv.refl _

def Carries (P : Sing X m → Prop) (c : Sc A X m) := ∀ x ∈ c.support, P x
def Within (U : Set X) (x : Sing X m) := ∀ t, run x t ∈ U
abbrev Inside (U : Set X) (c : Sc A X m) := Carries (Within U) c

def Fills (U : Set X) (c : Sc A X m) := ∃ a : Sc A X (m+1), Inside U a ∧ bd a = c

def Basis (U : Set X) (z : Sc A X m) := Inside U z ∧ Cycle z ∧
  (∀ c : Sc A X m, Inside U c → Cycle c → ∃ a : A, Fills U (c - a • z)) ∧
  ∀ a : A, Fills U (a • z) → a = 0

abbrev Pt := ℕ → ℂ

def Fits (N : ℕ) (x : Pt) :=
  (∀ j, N ≤ 2*j → x j = 0) ∧ (∀ j, N ≤ 2*j+1 → (x j).im = 0)

def square (N : ℕ) (x : Pt) := ∑ j ∈ range N, ‖x j‖^2

abbrev Sphere (N : ℕ) := {x : Pt // Fits N x ∧ square N x = 1}

def ray (r : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (((t / r * π : ℝ) : ℂ) * Complex.I)

def phase (a : ZMod (2*r)) := ray r a.val

def Order (N r : ℕ) := Even N ∨ r = 2

def period (r : ℕ) := if r = 2 then 1 else r
def skip (r : ℕ) := if r = 2 then 1 else 2

def expand (a : ZMod r) : ZMod (2*period r) := ↑(a.val * skip r)

def orbit (_h : Order N r) : Setoid (Sphere N) :=
  Relation.EqvGen.setoid fun x y => ∃ a : ZMod r, phase (expand a) • y.val = x.val

abbrev Lens (h : Order N r) := Quotient (orbit h)

lemma allowed_odd (k r : ℕ) : Order (2*k+2) r := Or.inl ⟨k+1, Nat.two_mul (k+1)⟩


lemma order_two (N : ℕ) : Order N 2 := Or.inr rfl

abbrev Odd (r : ℕ) [NeZero r] (k : ℕ) := Lens (allowed_odd k r)
abbrev EvenRP (k : ℕ) := Lens (order_two (2*k+1))

def LeastBasis {D : Type} [Preorder D] (f : Sc A X n → D) (t : D) : Prop :=
  (∃ z, Basis Set.univ z ∧ f z = t) ∧ ∀ z, Basis Set.univ z → t ≤ f z

def Weightless (A X : Type) [CommRing A] [TopologicalSpace X] (n t : ℕ) : Prop :=
  LeastBasis (fun z : Sc A X (n+1) => z.support.card) t

variable {B : Type} [CommRing B] (φ : A →+* B)

def coeff : Sc A X n →+ Sc B X n := Finsupp.mapRange.addMonoidHom φ.toAddMonoidHom

variable {D : Type} [NormedCommRing D]

def size (z : Sc D X n) := ∑ x ∈ z.support, ‖z x‖

def Rep (z c : Sc A X n) := Cycle c ∧ Fills Set.univ (c-z)

def LeastRep (D : Type) [NormedCommRing D] {X : Type} [TopologicalSpace X]
    {n : ℕ} (z : Sc D X n) (t : ℝ) :=
  (∃ c, Rep z c ∧ size c = t) ∧ ∀ c, Rep z c → t ≤ size c

def supportVolume (A X : Type) [CommRing A] [TopologicalSpace X] (n : ℕ) :=
  sInf {t : ℕ | ∃ z : Sc A X (n+1), Basis Set.univ z ∧ z.support.card = t}

def normVolume (D X : Type) [NormedCommRing D] [TopologicalSpace X] (n : ℕ) :=
  sInf {t : ℝ | ∃ z : Sc D X (n+1), Basis Set.univ z ∧ size z = t}

def sv (A : Type) [CommRing A] (r : ℕ) [NeZero r] (k : ℕ) :=
  supportVolume A (Odd r k) (2*k+1)

def nv (D : Type) [NormedCommRing D] (r : ℕ) [NeZero r] (k : ℕ) :=
  normVolume D (Odd r k) (2*k+1)

def pairings : ℕ → ℕ
  | 0 => 1
  | k+1 => pairings k * (2*k+1)

def constant (k : ℕ) : ℝ := pairings (k+1) * (5:ℝ)^k

def tally (f : A → ℕ) (z : Sc A X n) := ∑ x ∈ z.support, f (z x)

def tariffVolume (f : A → ℕ) (r : ℕ) [NeZero r] (k : ℕ) :=
  sInf {t : ℕ | ∃ z : Sc A (Odd r k) (2*k+2), Basis Set.univ z ∧ tally f z = t}

/-- The nonzero residue survives at a first level j+1. Its cost thereafter
is multiplied by p at each increase of precision. -/
def charge (p : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | b+1,x => if p^(b+1) ∣ x then 0 else max 1 (p * charge p b x)

def price (p b : ℕ) (x : ZMod (p^b)) := charge p b x.val

def quotientVolume (p b r k : ℕ) [NeZero r] :=
  (tariffVolume (price p b) r k : ℝ) / (p:ℝ)^(b-1)

def RationalVolume (p : ℕ) [Fact p.Prime] (X : Type) [TopologicalSpace X] (n : ℕ) (t : ℝ) :=
  (∃ z : Sc ℤ X (n+1), Basis Set.univ z) ∧
  ∀ z : Sc ℤ X (n+1), Basis Set.univ z → LeastRep ℚ_[p] (coeff (Int.castRingHom ℚ_[p]) z) t

abbrev PairLens (r k s j : ℕ) [NeZero r] [NeZero s] := Odd r k × Odd s j
def pairDim (k j : ℕ) := 2*k+1+(2*j+1)

abbrev ExampleP (p k a : ℕ) [Fact p.Prime] := PairLens p k (p^a) 1

def exSupport (A : Type) [CommRing A] (p k a : ℕ) [Fact p.Prime] :=
  supportVolume A (ExampleP p k a) (pairDim k 1)

def exMass (p k a : ℕ) [Fact p.Prime] := normVolume ℤ_[p] (ExampleP p k a) (pairDim k 1)

def basedVolume (p : ℕ) [Fact p.Prime] (z : Sc ℤ X n) :=
  sInf {t : ℝ | ∃ w, Rep (coeff (Int.castRingHom ℚ_[p]) z) w ∧ size w = t}

def PairGap (p k a : ℕ) [Fact p.Prime] :=
  (∃ z : Sc ℤ (ExampleP p k a) (pairDim k 1+1), Basis Set.univ z) ∧
  ∀ z : Sc ℤ (ExampleP p k a) (pairDim k 1+1), Basis Set.univ z →
    basedVolume p z < (exSupport (ZMod p) p k a : ℝ) ∧
    (exSupport (ZMod p) p k a : ℝ) < exMass p k a

def ClosedPair (r k s j : ℕ) [NeZero r] [NeZero s] :=
  CompactSpace (PairLens r k s j) ∧ ConnectedSpace (PairLens r k s j) ∧
  T2Space (PairLens r k s j) ∧
  ∀ x : PairLens r k s j, ∃ E : OpenPartialHomeomorph (PairLens r k s j)
    (Fin (pairDim k j) → ℝ), x ∈ E.source

def post (f : C(X,Y)) (x : Sing X m) : Sing Y m := run.symm (f.comp (run x))

def push (f : C(X,Y)) : Sc A X m →ₗ[A] Sc A Y m := applyCell fun x => cell (post f x)

def πL (h : Order N r) : C(Sphere N,Lens h) :=
  ⟨Quotient.mk _,continuous_quot_mk⟩

open scoped ComplexConjugate

theorem hopfTwo : Nat.AtLeastTwo (1+1) := by infer_instance

attribute [local instance] hopfTwo in
def hopfCoord (x : Pt) (j : ℕ) : ℂ :=
  if j = 0 then 2 * x 0 * conj (x 1) else
  if j = 1 then ((‖x 0‖^2 - ‖x 1‖^2 : ℝ) : ℂ) else 0

abbrev SourceD (r : ℕ) [NeZero r] := I × Odd r 1 ⊕ Sphere 3

def seams (r : ℕ) [NeZero r] : Setoid (SourceD r) :=
  Relation.EqvGen.setoid fun u v => ∃ x : Sphere 4, ∃ y : Sphere 3,
    y.val = hopfCoord x.val ∧ u = Sum.inl (0,πL (allowed_odd 1 r) x) ∧ v = Sum.inr y

abbrev Disc (r : ℕ) [NeZero r] := Quotient (seams r)

def rim (r : ℕ) [NeZero r] : C(Odd r 1,Disc r) :=
  ⟨fun x => Quotient.mk _ (Sum.inl (1,x)),continuous_quot_mk.comp
    (continuous_inl.comp (continuous_const.prodMk continuous_id))⟩

def heightD (j : Bool) (x : Sphere 3) : ℝ := if j then (x.val 1).re else -(x.val 1).re

def hemi (j : Bool) := {x : Sphere 3 | 0 ≤ heightD j x}

abbrev Fibre := {w : ℂ // ‖w‖ ≤ 1}

def Clutched (r : ℕ) [NeZero r] : Prop :=
  ∃ f : C(Disc r,Sphere 3), ∃ g : Bool → C(Disc r,ℂ),
    (∀ j, ∃ E : {x : Disc r // f x ∈ hemi j} ≃ₜ hemi j × Fibre,
      ∀ x, (E x).1.val = f x.val ∧ (E x).2.val = g j x.val ∧
        (x.val ∈ Set.range (rim r) ↔ ‖g j x.val‖ = 1)) ∧
    ∀ x, ((f x).val 1).re = 0 → g true x = (f x).val 0 ^ r * g false x

def DiscBasis (z : Sc A (Disc r) 5) : Prop :=
  ∃ c : Sc A (Odd r 1) 4, Basis Set.univ c ∧ bd z = push (rim r) c

def RimCycle (z : Sc A (Disc r) 5) : Prop :=
  ∃ c : Sc A (Odd r 1) 4, bd z = push (rim r) c

def RimFills (z : Sc A (Disc r) 5) : Prop :=
  ∃ c : Sc A (Odd r 1) 5, Fills Set.univ (z - push (rim r) c)

def RelativeBasis (z : Sc A (Disc r) 5) : Prop :=
  RimCycle z ∧
  (∀ w : Sc A (Disc r) 5, RimCycle w → ∃ t : A, RimFills (w - t • z)) ∧
  ∀ t : A, RimFills (t • z) → t = 0

def discSupport (A : Type) [CommRing A] (r : ℕ) [NeZero r] :=
  sInf {t : ℕ | ∃ z : Sc A (Disc r) 5, RelativeBasis z ∧ z.support.card = t}

def discMass (D : Type) [NormedCommRing D] (r : ℕ) [NeZero r] :=
  sInf {t : ℝ | ∃ z : Sc D (Disc r) 5, RelativeBasis z ∧ size z = t}

end Geo
end

open Geo

/-- All odd-dimensional lens spaces here have free rank-one top singular homology. -/
theorem lens_orientation (A : Type) [CommRing A] (r : ℕ) [NeZero r] (k : ℕ) :
    ∃ z : Sc A (Geo.Odd r k) (2*k+2), Basis Set.univ z := by
  sorry

/-- The projective space formulas, using the number of nonzero singular coefficients. -/
theorem projective_weightless (k : ℕ) :
    Weightless F (EvenRP (k+1)) (2*(k+1)) (2^(k+1)) ∧
    Weightless F (Geo.Odd 2 k) (2*k+1) (2^k) := by
  sorry

/-- Integral and 2-adic integral simplicial volumes of real projective space. -/
theorem projective_volumes (k : ℕ) :
    LeastBasis (fun z : Sc ℤ (Geo.Odd 2 k) (2*k+2) => size z) (2^k) ∧
    LeastBasis (fun z : Sc ℤ_[2] (Geo.Odd 2 k) (2*k+2) => size z) (2^k) := by
  sorry

/-- Exact singular weightless volume when the lens-space order is divisible by four. -/
theorem lens_weightless (r : ℕ) [NeZero r] (hm : 4 ∣ r) (k : ℕ) :
    Weightless F (Geo.Odd r (k+1)) (2*(k+1)+1) (3*2^k) := by
  sorry

/-- Every singular generator over the 2-adic integers has the stronger lower bound. -/
theorem lens_integral_adic (r : ℕ) [NeZero r] (hm : 8 ∣ r) (k : ℕ)
    (z : Sc ℤ_[2] (Geo.Odd r (k+1)) (2*(k+1)+2)) (e : Basis Set.univ z) :
    2^(k+2) ≤ size z := by
  sorry

/-- Every integral orientation has a minimal rational 2-adic representative of the stated size. -/
theorem lens_rational_adic {r : ℕ} [NeZero r] {a k : ℕ}
    (hm : r = 2^(a+1)) (l : a+1 ≤ k) :
    RationalVolume 2 (Geo.Odd r k) (2*k+1) (2^(a+1)) := by
  sorry

/-- Theorem 1, both strict comparisons on the same closed lens space. -/
theorem lens_separation {r : ℕ} [NeZero r] {a k : ℕ}
    (hm : r = 2^a) (ha : 3 ≤ a) (l : a ≤ k+1) :
    RationalVolume 2 (Geo.Odd r (k+1)) (2*(k+1)+1) (2^a) ∧
    Weightless F (Geo.Odd r (k+1)) (2*(k+1)+1) (3*2^k) ∧
    ((2:ℝ)^a < 3*2^k ∧ 3*2^k < (2:ℝ)^(k+2)) ∧
    (∀ z : Sc ℤ_[2] (Geo.Odd r (k+1)) (2*(k+1)+2), Basis Set.univ z → 2^(k+2) ≤ size z) := by
  sorry

/-- Both rational p-adic bounds for every prime dividing the order, in either orientation. -/
theorem lens_field_bounds {p r a k : ℕ} [Fact p.Prime] [NeZero r]
    (hm : p^(a+1) ∣ r) (ht : ¬ p^(a+2) ∣ r)
    {z : Sc ℤ (Geo.Odd r k) (2*k+2)} (g : Basis Set.univ z) :
    (∃ c, Rep (coeff (Int.castRingHom ℚ_[p]) z) c ∧ size c ≤ (p:ℝ)^(a+1)) ∧
    ∀ c, Rep (coeff (Int.castRingHom ℚ_[p]) z) c → min (2^k) ((p:ℝ)^(a+1)) ≤ size c := by
  sorry

/-- Dimension comparison for both coefficient choices and arbitrary covering order. -/
theorem lens_slicing {p r b : ℕ} [Fact p.Prime] [NeZero r] (hb : 0 < b) (d : p ∣ r) (k : ℕ) :
    2^k * sv (ZMod (p^b)) r 1 ≤ sv (ZMod (p^b)) r (k+1) ∧
    2^k * nv ℤ_[p] r 1 ≤ nv ℤ_[p] r (k+1) := by
  sorry

/-- A support obstruction for all fundamental cycles in dimension three. -/
theorem lens_torsion {p a b : ℕ} [Fact p.Prime] (ha : 0 < a) (hb : 0 < b) :
    (∀ c : Sc (ZMod (p^b)) (Geo.Odd (p^a) 1) 4, Basis Set.univ c →
      p^(min a b) ≤ 2^(c.support.card+1)) ∧
    ∀ c : Sc ℤ_[p] (Geo.Odd (p^a) 1) 4, Basis Set.univ c → p^a ≤ 2^(c.support.card+1) := by
  sorry

/-- The two-precision norm bound, without a prime-power restriction on the lens order. -/
theorem lens_reductions (p b r k : ℕ) [Fact p.Prime] [NeZero r] :
    let a := ((p:ℝ)^b)⁻¹
    (sv (ZMod p) r k : ℝ) + a * ((sv (ZMod (p^(b+1))) r k : ℝ) - sv (ZMod p) r k) ≤
      nv ℤ_[p] r k := by
  sorry

/-- The divided shuffle bounds, with the binary addition-chain estimate. -/
theorem lens_shuffle (p a b k : ℕ) [Fact p.Prime] (ha : 0 < a) (hb : 0 < b) :
    (sv (ZMod (p^b)) (p^a) k : ℝ) ≤
      pairings (k+1) * (1 + 2 * Real.logb 2 p * min a b) ^ k ∧
    nv ℤ_[p] (p^a) k ≤ pairings (k+1) *
      (1 + 2 * Real.logb 2 p * ∑ i ∈ Finset.range a, (p:ℝ)⁻¹ ^ i) ^ k := by
  sorry

/-- Theorem 2 with one explicit dimension constant for the two upper bounds. -/
theorem lens_growth (p a b k : ℕ) [Fact p.Prime] (ha : 0 < a) (hb : 0 < b) :
    let D := min a b * Real.logb 2 p
    (2^k * max 2 (D-1) ≤ (sv (ZMod (p^b)) (p^a) (k+1) : ℝ) ∧
      (sv (ZMod (p^b)) (p^a) (k+1) : ℝ) ≤ Geo.constant (k+1)*D^(k+1)) ∧
    (2^k * max 2 (Real.logb 2 p - 1) ≤ nv ℤ_[p] (p^a) (k+1) ∧
      nv ℤ_[p] (p^a) (k+1) ≤ Geo.constant (k+1)*Real.logb 2 p^(k+1)) := by
  sorry

/-- The absolute comparisons in dimension three, with constants 1/2 and 15. -/
theorem lens_dimension_three (p a b : ℕ) [Fact p.Prime] (ha : 0 < a) (hb : 0 < b) :
    let D := min a b * Real.logb 2 p
    D / 2 ≤ (sv (ZMod (p^b)) (p^a) 1 : ℝ) ∧
    (sv (ZMod (p^b)) (p^a) 1 : ℝ) ≤ 15*D ∧
    Real.logb 2 p / 2 ≤ nv ℤ_[p] (p^a) 1 ∧ nv ℤ_[p] (p^a) 1 ≤ 15 * Real.logb 2 p := by
  sorry

/-- Theorem 2, the positive gap persists for every sufficiently large exponent. -/
theorem lens_eventual_gap (p k : ℕ) [Fact p.Prime] :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ a : ℕ, N ≤ a →
      (sv (ZMod p) (p^a) (k+1) : ℝ) + η ≤ nv ℤ_[p] (p^a) (k+1) := by
  sorry

/-- The cost scale computes exactly the minimum p-adic absolute value among lifts. -/
theorem lens_quotient_norm (p b : ℕ) [Fact p.Prime] (hb : 0 < b) (x : ZMod (p^b)) :
    IsLeast {q : ℝ | ∃ y : ℤ_[p], PadicInt.toZModPow b y = x ∧ ‖y‖ = q}
      ((price p b x : ℝ) / (p:ℝ)^(b-1)) := by
  sorry

/-- Proposition 7, eventual stabilization for both norms. -/
theorem lens_stabilization (p b k : ℕ) [Fact p.Prime] (hb : 0 < b) :
    ∃ t : ℕ, ∃ q : ℝ, ∃ n : ℕ, ∀ a ≥ n,
      sv (ZMod (p^b)) (p^a) k = t ∧ quotientVolume p b (p^a) k = q := by
  sorry

/-- Proposition 7, arbitrarily many levels separated simultaneously for both norms. -/
theorem lens_precisions (p k : ℕ) [Fact p.Prime] :
    ∃ f : ℕ → ℕ, f 0 = 1 ∧ StrictMono f ∧ ∀ n a : ℕ, f n ≤ a →
      StrictMonoOn (fun i => sv (ZMod (p^(f i))) (p^a) (k+1)) (Set.Iic n) ∧
      StrictMonoOn (fun i => quotientVolume p (f i) (p^a) (k+1)) (Set.Iic n) := by
  sorry

/-- The two closed hemispheres carry product charts with transition z ↦ z^r. -/
theorem disc_clutching (r : ℕ) [NeZero r] : Clutched r := by
  sorry

/-- Relative generators exist and are detected exactly on the boundary. -/
theorem disc_orientation (A : Type) [CommRing A] (r : ℕ) [NeZero r] :
    (∃ z : Sc A (Disc r) 5, RelativeBasis z) ∧
    ∀ z : Sc A (Disc r) 5, RelativeBasis z ↔ DiscBasis z := by
  sorry

/-- The weightless mod-p upper bound is uniform over all positive multiples of p. -/
theorem disc_uniform_support (p : ℕ) [Fact p.Prime] :
    ∃ t : ℕ, ∀ r : ℕ, ∀ [NeZero r], p ∣ r → discSupport (ZMod p) r ≤ t := by
  sorry

/-- Theorem 9 for the disc bundle of Euler number p^a. -/
theorem disc_eventual_gap (p : ℕ) [Fact p.Prime] :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ a ≥ N,
      (discSupport (ZMod p) (p^a) : ℝ) + η ≤ discMass ℤ_[p] (p^a) := by
  sorry

/-- Product bounds on arbitrary generators and a shuffle construction realizing the upper bound. -/
theorem lens_products (A : Type) [CommRing A] (r k s j : ℕ) [NeZero r] [NeZero s]
    (u : 1 < r) (v : 1 < s) :
    ClosedPair r k s j ∧
    (∀ z : Sc A (PairLens r k s j) (pairDim k j+1), Basis Set.univ z →
      sv A r k ≤ z.support.card ∧ sv A s j ≤ z.support.card) ∧
    (∃ z : Sc A (PairLens r k s j) (pairDim k j+1), Basis Set.univ z ∧
      z.support.card ≤ sv A r k * sv A s j * (pairDim k j).choose (2*j+1)) := by
  sorry

/-- Corollary 8, both strict comparisons on the same closed connected oriented manifold. -/
theorem lens_product_separation (p : ℕ) [Fact p.Prime] :
    ∃ k a : ℕ, 0 < k ∧ 0 < a ∧ ClosedPair p k (p^a) 1 ∧ PairGap p k a := by
  sorry

/-- Binary addition-chain estimates with a single word for the zero pair. -/
theorem lens_three_binary (p : ℕ) [Fact p.Prime] :
    ∃ l : ℕ, 2+3*(l:ℝ) < 6*Real.logb 2 p ∧ ∀ a b : ℕ, 0 < a → 0 < b →
      (sv (ZMod (p^b)) (p^a) 1 : ℝ) ≤ 1 + 3*l*(min a b : ℕ) ∧
      nv ℤ_[p] (p^a) 1 ≤ 1 + 3*l*∑ i ∈ Finset.range a, (p:ℝ)⁻¹ ^ i := by
  sorry

/-- Precision six suffices in dimension three at every prime. -/
theorem lens_precision_six (p a : ℕ) [Fact p.Prime] (ha : 6 ≤ a) :
    sv (ZMod p) (p^a) 1 < sv (ZMod (p^6)) (p^a) 1 ∧
    (sv (ZMod p) (p^a) 1 : ℝ) + ((p:ℝ)^5)⁻¹ ≤ nv ℤ_[p] (p^a) 1 := by
  sorry

end CyclicBar
