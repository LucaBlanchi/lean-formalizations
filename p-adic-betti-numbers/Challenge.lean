module

public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Data.Fintype.BigOperators

@[expose] public noncomputable section

namespace PadicBetti

open Classical Finset Filter
open scoped Topology

/- The two comparisons on a selected character. -/
section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- At the selected character, h averages on either side of P and its powers
commute with each nontrivial residue power of a up to a nontrivial scalar. -/
structure Relations (T : ℕ) (η : K) (h a P : Module.End K V) : Prop where
  hp : ∀ x, h (P x) = P x
  ph : ∀ x, P (h x) = P x
  periodic : ∀ x, (a ^ T) x = η • x
  phase : ∀ i : ℕ, 0 < i → i < T → ∃ (u : ℕ) (c : K), c ≠ 1 ∧
    ∀ x, (h ^ u) ((a ^ i) x) = c • (a ^ i) ((h ^ u) x)

def S (a P L : Module.End K V) (v : ℕ) : Module.End K V := P * a^v * L
def R (a P L : Module.End K V) (v : ℕ) : Module.End K V := P * a^(v+1) * (L*L)

end

/- Digits, coefficient characteristics, and the required arithmetic outcome. -/
variable {p : ℕ} [hp : Fact p.Prime]

def residue (x : ℤ_[p]) (k : ℕ) := (PadicInt.toZModPow k x).val

def digitAt (x : ℤ_[p]) (k : ℕ) := residue x (k+1) / p^k

def GoodChar (p q : ℕ) : Prop := q = 0 ∨ q.Prime ∧ q ≠ p

/-- Conditions (2), (3), (3), tested at depth k. -/
def Accepts (w u v : ℤ_[p]) (q k : ℕ) : Prop :=
  digitAt w k = 1 ∧ q ∣ p^k - residue u k ∧ q ∣ p^k - residue v k

abbrev Outside (p : ℕ) (S : Set ℕ) := {q : ℕ // GoodChar p q ∧ q ∉ S}

def Outcome (p : ℕ) [Fact p.Prime] (S : Set ℕ) (z : ℤ) (x : ℕ → ℤ_[p]) : Prop :=
  (∀ q, GoodChar p q → q ∈ S → ∃ n : ℤ, x q = (n : ℤ_[p])) ∧
  ((0 ∈ S ∨ S.Finite) → ∀ q, GoodChar p q → q ∈ S → x q = (z : ℤ_[p])) ∧
  AlgebraicIndependent ℚ (fun q : Outside p S => (x q.val : ℚ_[p]))

/-- The nonconstant contribution in §5, summed over all depths. -/
def increments (s b D : ℕ) (c : ℤ) (w u v : ℤ_[p]) (q n : ℕ) : ℤ_[p] :=
  ∑ k ∈ range n, if s < k ∧ Accepts w u v q k then
      (c : ℤ_[p]) * (p : ℤ_[p])^(b+D*k) else 0

namespace Affine

/- Functions on the finite affine group of order (p^M)^2. The two
operators are right translations in coordinates with multiplication
(x,y)(x',y')=(x+(1+p²x)x',y+(1+p²x)y'). -/
abbrev Grid (p M : ℕ) (K : Type) := ZMod (p^M) → ZMod (p^M) → K

section
variable (p M : ℕ) (K : Type) [Field K]

/-- Right translation by the generator in the normal cyclic subgroup. -/
def A : Module.End K (Grid p M K) where
  toFun f x y := f x (y + ((1+p^2*x.val : ℕ) : ZMod (p^M)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end
def H (p M : ℕ) (K : Type) [Field K] : Module.End K (Grid p M K) where
  toFun f x y := f (x + (1 + (p:ZMod (p^M))^2*x)) y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- At each step there is just one free wire. A superscript v in
`project v` stands for the translation associated to an input letter. -/
inductive Step
  | invert
  | project (v : ℕ)

namespace Step

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable (a H : Module.End K V)

def diff : Step → Module.End K V
  | invert => a-1
  | project _ => H-1

/-- Linear expression for the output via the additional input u. -/
def wire (s : Step) (x u : V) : V :=
  match s with
  | invert => (a-1) u
  | project v => (a^v) x - (H-1) u

/-- One homogeneous equation. Uses only additions, subtractions and
translations, including the letter acting by a^v. -/
def check (s : Step) (x u : V) : V :=
  match s with
  | invert => (a-1) ((a-1) (wire a H invert x u) - x)
  | project v => (H-1) (wire a H (project v) x u)

/-- The wires, equations and final output for one word. -/
def run : (l : List Step) → V → (Fin l.length → V) → V → Prop
  | [], x, _, y => y=x
  | s::l, x, u, y => check a H s x (u 0)=0 ∧
      run l (wire a H s x (u 0)) (fun i => u i.succ) y

def sWord (v : ℕ) : List Step := [invert,project v]
def rWord (v : ℕ) : List Step := [invert,invert,project (v+1)]

def sPower (v : ℕ) : ℕ → List Step
  | 0 => []
  | n+1 => sWord v ++ sPower v n

end Step

open Step

inductive Test
  | digit
  | first
  | second
  deriving DecidableEq

instance : Fintype Test := ⟨{.digit,.first,.second},by intro t; cases t <;> simp⟩

abbrev Side := Test × Bool

/-- The two sides of each comparison. Left is false. When c is false
only the digit test is active. -/
def words (p j w u v : ℕ) (c : Bool) : Side → List Step
  | (.digit,false) => sPower 0 (p*j) ++ sPower w p
  | (.digit,true) => sPower 1 (p*(j+1))
  | (.first,false) => if c then sWord 0 ++ rWord u else []
  | (.first,true) => if c then sWord u ++ rWord 0 else []
  | (.second,false) => if c then sWord 0 ++ rWord v else []
  | (.second,true) => if c then sWord v ++ rWord 0 else []

section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- At each comparison a common terminal value is required. The auxiliary
wires are indexed by side and operation. -/
abbrev Ports (l : Side → List Step) := Σ i : Side, Fin (l i).length

def runs (a H : Module.End K V) (l : Side → List Step) (x : V) (u : Ports l → V) : Prop :=
  ∀ t, ∃ y,
    run a H (l (t,false)) x (fun i => u ⟨(t,false),i⟩) y ∧
    run a H (l (t,true)) x (fun i => u ⟨(t,true),i⟩) y

end

def plan (j : ℕ) (c : Bool) (w u v : ℤ_[p]) (M : ℕ) :=
  words p j (residue w M) (residue u M) (residue v M) c

abbrev Raw (j : ℕ) (c : Bool) (K : Type) (w u v : ℤ_[p]) (M : ℕ) :=
  Grid p M K × Grid p M K × (Ports (plan j c w u v M) → Grid p M K)

/-- The actual system over translations. Only the two generators and the
three marked powers appear. No averaging or division occurs here. -/
def valid (j : ℕ) (c : Bool) (K : Type) [Field K] (w u v : ℤ_[p]) (M : ℕ)
    (r : Raw j c K w u v M) : Prop :=
  (H p M K - 1) r.1 = 0 ∧ (A p M K ^ (p^4)-1) r.2.1 = r.1 ∧
  runs (A p M K) (H p M K) (plan j c w u v M) r.1 r.2.2

/-- A single low-digit gate. The extra letter is a^d where d is 1 or p. -/
def gate (p M : ℕ) [Fact p.Prime] (K : Type) [Field K] (d : ℕ) : Submodule K (Grid p M K) :=
  LinearMap.ker (H p M K - 1) ⊓ LinearMap.ker (A p M K ^ d - 1)

def gates (p M : ℕ) [Fact p.Prime] (K : Type) [Field K] (r : ℕ) :=
  ∑ i ∈ range (p^4), Module.finrank K (gate p M K (if i < r then p else 1))

def nullity (j : ℕ) (c : Bool) (K : Type) [Field K] (w u v : ℤ_[p]) (M : ℕ) :=
  Module.finrank K (Submodule.span K {r | valid j c K w u v M r})

/-- The sum of the nullities of finitely many systems of fixed size. -/
def total (K : Type) [Field K] (r : ℕ) (b w u v : ℤ_[p]) (M : ℕ) :=
  gates p M K r + (∑ j ∈ range p, j * nullity j false K b b b M) +
    nullity 1 true K w u v M

end Affine

/-- §3. A digit comparison and a test for divisibility by the characteristic. -/
theorem compression_tests {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {T p q : ℕ} {η : K} {h a P L : Module.End K V}
    (c : ℕ) [CharP K c] (hp : 1 < p) (hq : 0 < q)
    (hη : IsPrimitiveRoot η (p*q)) (d : Relations T η h a P) (hL : (a-1)*L=1)
    {x : V} (hx : P x = x) (hn : x ≠ 0) (k j : ℕ) {r : ℕ} (hr : 0 < r) (hr' : r < T) :
    (((S a P L (k*T+r))^q) ((S a P L 0 ^ (q*j)) x) =
        (S a P L 1 ^ (q*(j+1))) x ↔ k ≡ j [MOD p]) ∧
    (R a P L (k*T+r) (S a P L 0 x) = R a P L 0 (S a P L (k*T+r) x) ↔ c ∣ T-r) := by
  sorry

/-- §§3–5. The arithmetic prescription for arbitrary weight progression
with a common offset. -/
theorem increment_prescription {p : ℕ} [Fact p.Prime]
    (S : Set ℕ) (z : ℤ) (s b D : ℕ) (hD : 0 < D)
    (c : ℤ) (hc : c ≠ 0) :
    ∃ (w u v B : ℤ_[p]) (y : ℕ → ℤ_[p]),
      residue w 1 = 1 ∧ residue u 1 = 1 ∧ residue v 1 = 1 ∧
      (∀ q : ℕ, GoodChar p q →
        Tendsto (fun n => B + increments s b D c w u v q n) atTop (𝓝 (y q))) ∧
      Outcome p S z y := by
  sorry

/-- Finite-level dimension with the auxiliary variables included.
The final two terms count the cutoff wire and the test wires. -/
theorem finite_nullity {p : ℕ} [hp : Fact p.Prime] (M j : ℕ) (hM : 4 ≤ M)
    (hj : j < p) (c : Bool) (w u v : ℤ_[p]) (hw : residue w 1=1)
    (hu : residue u 1=1) (hv : residue v 1=1) (q : ℕ) (hq : GoodChar p q)
    (K : Type) [Field K] [CharP K q] :
    (∃ X : Submodule K (Affine.Raw j c K w u v M),
      ∀ r, r ∈ X ↔ Affine.valid j c K w u v M r) ∧
    Affine.nullity j c K w u v M =
      (∑ n ∈ range (M+1), if 4 < n ∧ digitAt w (n-2) = j ∧
        (c=true → q ∣ p^(n-2) - residue u (n-2) ∧ q ∣ p^(n-2) - residue v (n-2))
        then (p^n).totient else 0) +
      (p^M * p^4 + Fintype.card (Affine.Ports (Affine.plan j c w u v M)) * p^M) := by
  sorry

/-- §§3–5, affine case. Every common limit for the same finite systems. -/
theorem common_affine_tower {p : ℕ} [Fact p.Prime]
    (z : ℤ_[p]) :
    ∃ (r : ℕ) (b : ℤ_[p]), r < p^4 ∧ residue b 1=1 ∧
      ∀ q : ℕ, GoodChar p q → ∀ (K : Type) [Field K] [CharP K q],
        Tendsto (fun n => 1 + (Affine.total K r b 1 1 1 (n+4) : ℤ_[p])) atTop (𝓝 z) := by
  sorry

/-- §§3–5, affine case. Prescribed integral characteristics and simultaneous
algebraic independence elsewhere. The leading 1 is the Euler shift. -/
theorem simultaneous_affine_tower {p : ℕ} [Fact p.Prime]
    (S : Set ℕ) (z : ℤ) :
    ∃ (r : ℕ) (b w u v : ℤ_[p]) (y : ℕ → ℤ_[p]), r < p^4 ∧
      residue b 1=1 ∧ residue w 1=1 ∧ residue u 1=1 ∧ residue v 1=1 ∧
      (∀ q : ℕ, GoodChar p q → ∀ (K : Type) [Field K] [CharP K q],
        Tendsto (fun n => 1 + (Affine.total K r b w u v (n+4) : ℤ_[p])) atTop (𝓝 (y q))) ∧
      Outcome p S z y := by
  sorry

namespace Covers

/-- Two orientations of the boundary of one face. -/
def orientation {A : Type} (w : List (A × Bool)) (b : Bool) :=
  if b then w else FreeGroup.invRev w

/-- Any oriented subword occupying at least a sixth of its relator
determines the relator, its orientation and the marked starting position.
The positions are read modulo the length. In particular shorter periods
of a single relator are excluded. -/
def Sixth {A I : Type} (f : I → List (A × Bool)) : Prop :=
  (∀ i, 0 < (f i).length ∧ FreeGroup.IsCyclicallyReduced (f i)) ∧
  ∀ (i j : I) (u v : Bool) (k l m : ℕ), k < (f i).length → l < (f j).length →
    (f i).length ≤ 6*m →
    (∀ t < m, (orientation (f i) u)[(k+t)%(f i).length]? =
      (orientation (f j) v)[(l+t)%(f j).length]?) → i=j ∧ u=v ∧ k=l

variable (K Γ : Type) [Field K] [Group Γ]

/-- First cohomology with trivial coefficients, as additive characters. -/
def first : Submodule K (Γ → K) where
  carrier := {d | ∀ x y, d (x*y) = d x + d y}
  zero_mem' := by intro x y; simp
  add_mem' := by
    intro f g hf hg x y
    simp only [Pi.add_apply, hf x y, hg x y]
    abel
  smul_mem' := by
    intro a f hf x y
    simp only [Pi.smul_apply, hf x y, smul_add]

def bettiOne := Module.finrank K (first K Γ)

def Chain {D : Type} [Group D] [TopologicalSpace D] (U : ℕ → Subgroup D) : Prop :=
  (∀ i, IsOpen (U i : Set D)) ∧ (∀ i, (U i).Normal) ∧ Antitone U ∧ (⨅ i, U i) = ⊥

/-- All the specified values occur on the same homomorphism, independently
of coefficient field and choice of open normal chain. -/
def Across (Γ D : Type) [Group Γ] [Group D] [TopologicalSpace D] (y : ℕ → ℤ_[p]) : Prop :=
  ∃ π : Γ →* D, DenseRange π ∧ ∀ q : ℕ, GoodChar p q →
    ∀ (K : Type) [Field K] [CharP K q], ∀ U : ℕ → Subgroup D, Chain U →
      Tendsto (fun i => (bettiOne K ((U i).comap π) : ℤ_[p])) atTop (𝓝 (y q))

/-- The noncommutative two-dimensional affine target in integral coordinates.
Its open normal chain also records the pro-p property. -/
def AffineModel (p : ℕ) [Fact p.Prime] (D : Type) [Group D] [TopologicalSpace D] : Prop :=
  CompactSpace D ∧ IsTopologicalGroup D ∧ IsMulTorsionFree D ∧
  (∀ U : Subgroup D, U.index ≠ 0 → ∃ a ∈ U, ∃ b ∈ U, a*b ≠ b*a) ∧
  (∃ c : D ≃ₜ ℤ_[p] × ℤ_[p], ∀ g h : D,
    c (g*h) = ((c g).1 + (1 + (p:ℤ_[p])^2 * (c g).1) * (c h).1,
               (c g).2 + (1 + (p:ℤ_[p])^2 * (c g).1) * (c h).2)) ∧
  ∃ U : ℕ → Subgroup D, Chain U ∧ ∀ i, (U i).index = p^(2*i)

end Covers

/-- Theorem 1 for the compact two-dimensional affine group, including
the C′(1/6) presentation and independence of the open normal chain. -/
theorem affine_betti_realization (p : ℕ) [Fact p.Prime] :
    ∃ (A I D : Type) (_ : Fintype A) (_ : Fintype I) (_ : Group D) (_ : TopologicalSpace D)
      (w : I → List (A × Bool)), Covers.Sixth w ∧ Covers.AffineModel p D ∧
      let Γ := PresentedGroup (Set.range fun i => FreeGroup.mk (w i))
      (∀ α : ℤ_[p], Covers.Across Γ D (fun _ => α)) ∧
      (∀ (S : Set ℕ) (z : ℤ), ∃ y : ℕ → ℤ_[p], Outcome p S z y ∧ Covers.Across Γ D y) := by
  sorry

namespace Power

open Covers

variable {p : ℕ} [hp : Fact p.Prime]

abbrev Two (R : Type) [CommRing R] := Matrix.SpecialLinearGroup (Fin 2) R

def InjectiveAcross (Γ D : Type) [Group Γ] [Group D] [TopologicalSpace D] (y : ℕ → ℤ_[p]) : Prop :=
  ∃ π : Γ →* D, Function.Injective π ∧ DenseRange π ∧ ∀ q : ℕ, GoodChar p q →
    ∀ (K : Type) [Field K] [CharP K q], ∀ U : ℕ → Subgroup D, Chain U →
      Tendsto (fun i => (bettiOne K ((U i).comap π) : ℤ_[p])) atTop (𝓝 (y q))

def Separates (G : Type) [Group G] : Prop :=
  ∀ s : Finset G, ∃ f : G →* FreeGroup Bool, ∀ x ∈ s, x ≠ 1 → f x ≠ 1

def ProTarget (p : ℕ) (D : Type) [Group D] [TopologicalSpace D] : Prop :=
  CompactSpace D ∧ IsTopologicalGroup D ∧
  (∀ (g : D) (n : ℕ), 0 < n → g^n = 1 → g = 1) ∧
  ∃ U : ℕ → Subgroup D, Chain U ∧ ∀ i, ∃ n : ℕ, (U i).index = p^n

end Power

/-- Variant of Theorem 2 with several relators. The source is fully residually free.
The target is the product of the affine model and an open subgroup of SL₂(ℤₚ). -/
theorem embedded_betti_realization (p : ℕ) [Fact p.Prime] :
    ∃ (A I D : Type) (_ : Fintype A) (_ : Fintype I) (_ : Group D) (_ : TopologicalSpace D)
      (w : I → FreeGroup A) (L : Subgroup (Power.Two ℤ_[p])),
      IsOpen (L : Set (Power.Two ℤ_[p])) ∧ Covers.AffineModel p D ∧ Power.ProTarget p (D × L) ∧
      let Γ := PresentedGroup (Set.range w)
      Power.Separates Γ ∧ (∀ α : ℤ_[p], Power.InjectiveAcross Γ (D × L) (fun _ => α)) ∧
      (∀ (S : Set ℕ) (z : ℤ), ∃ y : ℕ → ℤ_[p], Outcome p S z y ∧
        Power.InjectiveAcross Γ (D × L) y) := by
  sorry

/-- The arithmetic and embedding assertions of Theorem 2 with a single defining word. -/
theorem one_relator_realization (p : ℕ) [Fact p.Prime] :
    ∃ (A D : Type) (_ : Fintype A) (_ : Group D) (_ : TopologicalSpace D)
      (w : FreeGroup A) (L : Subgroup (Power.Two ℤ_[p])),
      IsOpen (L : Set (Power.Two ℤ_[p])) ∧ Covers.AffineModel p D ∧ Power.ProTarget p (D × L) ∧
      let Γ := PresentedGroup {w}
      Power.Separates Γ ∧ (∀ α : ℤ_[p], Power.InjectiveAcross Γ (D × L) (fun _ => α)) ∧
      (∀ (S : Set ℕ) (z : ℤ), ∃ y : ℕ → ℤ_[p], Outcome p S z y ∧
        Power.InjectiveAcross Γ (D × L) y) := by
  sorry

end PadicBetti
