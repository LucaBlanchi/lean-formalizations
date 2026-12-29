module

public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Finset.Max
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

open Finset Module MeasureTheory
namespace CapVolume

noncomputable section

universe u v w
variable {X : SSet.{u}} {R : Type v} [CommRing R] {K : Type v} [Field K]
  {m n d e q : ℕ}

section
open scoped Simplicial

/-- The order map selecting vertices starting at offset `k`. All uses as faces
satisfy `k + d ≤ n`; truncation just makes the function total. -/
def segment (d n k : ℕ) : ⦋d⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom {
    toFun := fun j => ⟨min (k + j.val) n, by omega⟩
    monotone' := by
      intro i j h
      change i.val ≤ j.val at h
      exact show min (k + i.val) n ≤ min (k + j.val) n by omega
  }

/-- Skip vertex `i` of an `(n + 1)`-simplex (the last vertex for `i > n`). -/
def skip (n i : ℕ) : ⦋n⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.mkHom {
    toFun := fun j => ⟨if j.val < i then j.val else j.val + 1, by split <;> omega⟩
    monotone' := by
      intro a b h
      change a.val ≤ b.val at h
      change (if a.val < i then a.val else a.val + 1) ≤ (if b.val < i then b.val else b.val + 1)
      split_ifs <;> omega
  }

def front (d : ℕ) (x : X _⦋n⦌) : X _⦋d⦌ := X.map (segment d n 0).op x

def back (q : ℕ) (x : X _⦋n⦌) : X _⦋q⦌ := X.map (segment q n (n-q)).op x

def face (i : ℕ) (x : X _⦋n+1⦌) : X _⦋n⦌ := X.map (skip n i).op x

/-- An unnormalized cocycle with values in an arbitrary module. -/
def Closed (R : Type v) [CommRing R] {V : Type w} [AddCommGroup V] [Module R V]
    (a : X _⦋d⦌ → V) : Prop :=
  ∀ x : X _⦋d+1⦌, ∑ i ∈ range (d+2), (-1:R)^i • a (face i x) = 0

/-- Unnormalized simplicial chains. -/
abbrev Chains (R : Type v) [CommRing R] (X : SSet.{u}) (d : ℕ) := X _⦋d⦌ →₀ R

/-- Submodule of chains supported on the subcomplex. -/
def subchains (R : Type v) [CommRing R] (A : X.Subcomplex) (d : ℕ) :
    Submodule R (Chains R X d) :=
  Submodule.span R ((fun x => Finsupp.single x 1) '' A.obj _)

/-- Boundary of a simplex, keeping all faces, including degeneracies. -/
def boundary (R : Type v) [CommRing R] (x : X _⦋n+1⦌) : Chains R X n :=
  ∑ i ∈ range (n+2), (-1:R)^i • Finsupp.single (face i x) 1

/-- A relative cycle has boundary supported on the subcomplex. -/
def RelativeCycle (A : X.Subcomplex) :
    {m : ℕ} → Chains R X m → Prop := fun {m} c => match m, c with
  | Nat.zero, _ => True
  | n+1, c => ∑ j : c.support, c j • boundary R j.val ∈ subchains R A n

/-- Relations on chains used in comparing relative homology classes. -/
def relations (R : Type v) [CommRing R] (A : X.Subcomplex) (d : ℕ) :
    Submodule R (Chains R X d) :=
  subchains R A d ⊔ Submodule.span R (Set.range (boundary (n := d) R))

/-- The ambient quotient containing relative homology as its submodule of cycle classes. -/
abbrev ModBoundaries (R : Type v) [CommRing R] (A : X.Subcomplex) (d : ℕ) :=
  Chains R X d ⧸ relations R A d

/-- The universal relative cocycle. -/
def classOf (R : Type v) [CommRing R] (A : X.Subcomplex) (x : X _⦋d⦌) : ModBoundaries R A d :=
  (relations R A d).mkQ (Finsupp.single x 1)

/-- Absolute cocycles. -/
def cocycles (R : Type v) [CommRing R] (X : SSet.{u}) (d : ℕ) :
    Submodule R (X _⦋d⦌ → R) where
  carrier := {a | Closed R a}
  zero_mem' := by intro x; simp
  add_mem' := by
    intro a b ha hb x
    simp only [Pi.add_apply, smul_add, sum_add_distrib, ha x, hb x, zero_add]
  smul_mem' := by
    intro r a ha x
    simp only [Pi.smul_apply, smul_comm _ r, ← smul_sum, ha x, smul_zero]

/-- Front-face evaluation weighted by the chain coefficients. -/
def word (c : Chains R X m) (d : ℕ) : cocycles R X d →ₗ[R] (↥c.support → R) where
  toFun := fun a j => c j * a.val (front d j.val)
  map_add' := by intros; ext; simp [mul_add]
  map_smul' := by intros; ext; simp [mul_left_comm]

/-- Read the same word against the last q+1 vertices. -/
def readBack (A : X.Subcomplex) (c : Chains R X m) (q : ℕ) :
    (↥c.support → R) →ₗ[R] ModBoundaries R A q where
  toFun := fun w => ∑ j : c.support, w j • classOf R A (back q j.val)
  map_add' := by intros; simp [add_smul, sum_add_distrib]
  map_smul' := by intros; simp [smul_sum, smul_smul]

/-- Capping an absolute cocycle with c, taken modulo relative boundaries. -/
def cap (A : X.Subcomplex) (c : Chains R X m) (d : ℕ) :
    cocycles R X d →ₗ[R] ModBoundaries R A (m-d) :=
  (readBack A c (m-d)).comp (word c d)

def δ (R : Type v) [CommRing R] {V : Type w} [AddCommGroup V] [Module R V] (a : X _⦋d⦌ → V)
    (x : X _⦋d+1⦌) : V := ∑ i ∈ range (d+2), (-1:R)^i • a (face i x)

/-- Relative cycles before passage to any quotient. -/
def cycles (R : Type v) [CommRing R] (A : X.Subcomplex) :
    (d : ℕ) → Submodule R (Chains R X d) := fun d => match d with
  | Nat.zero => ⊤
  | d+1 => (subchains R A d).comap (Finsupp.linearCombination R (boundary R))

/-- Relative homology as cycle classes inside all chains modulo boundaries. -/
def homology (R : Type v) [CommRing R] (A : X.Subcomplex) (d : ℕ) :
    Submodule R (ModBoundaries R A d) :=
  (cycles R A d).map (relations R A d).mkQ

/-- All absolute coboundaries. -/
def exacts (R : Type v) [CommRing R] (X : SSet.{u}) :
    (d : ℕ) → Submodule R (X _⦋d⦌ → R) := fun d => match d with
  | Nat.zero => ⊥
  | d+1 => {
      carrier := Set.range (δ R (X := X) (d := d) (V := R))
      zero_mem' := by
        refine ⟨0, ?_⟩
        funext x
        simp [δ]
      add_mem' := by
        rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
        refine ⟨a+b, ?_⟩
        funext x
        simp only [δ, Pi.add_apply, smul_add, sum_add_distrib]
      smul_mem' := by
        rintro r _ ⟨a,rfl⟩
        refine ⟨r • a, ?_⟩
        funext x
        simp only [δ, Pi.smul_apply, smul_comm _ r, smul_sum]
    }

/-- The submodule of coboundaries viewed inside cocycles. -/
def coboundaries (R : Type v) [CommRing R] (X : SSet.{u}) (d : ℕ) :
    Submodule R (cocycles R X d) :=
  (exacts R X d).comap (cocycles R X d).subtype

abbrev Cohomology (R : Type v) [CommRing R] (X : SSet.{u}) (d : ℕ) :=
  cocycles R X d ⧸ coboundaries R X d

def layers (c : Chains R X m) (s : Finset ℕ) : Submodule R (↥c.support → R) :=
  s.sup fun i => (word c i).range

def degrees (m ε : ℕ) : Finset ℕ := (range (m+1)).filter (fun d => d % 2 = ε)

/-- A representative of the relative homology class. -/
def representative (A : X.Subcomplex) (α : homology R A m) : Chains R X m :=
  Classical.choose (Submodule.mem_map.mp α.property)

/-- The cap image in chains modulo relative boundaries. -/
def capImage (A : X.Subcomplex) (α : homology R A m) (d : ℕ) :
    Submodule R (ModBoundaries R A (m-d)) :=
  (cap A (representative A α) d).range

/- Number of simplices with nonzero coefficient outside the subcomplex. -/
open Classical in
def relativeSupport (A : X.Subcomplex) (c : Chains R X m) :=
  c.support.filter (fun x => x ∉ A.obj _)

/-- Least support size of a relative representative. -/
def volume (A : X.Subcomplex) (α : homology R A m) : ℕ :=
  sInf { n | ∃ c : Chains R X m, RelativeCycle A c ∧ (relations R A m).mkQ c = α.val ∧
    (relativeSupport A c).card = n }

def total (A : X.Subcomplex) (α : homology K A m) (ε : ℕ) : ℕ :=
  ∑ d ∈ degrees m ε, finrank K (capImage A α d)

/-- The product of the principal ideals of the coefficients. -/
def weighted (c : Chains R X m) : Submodule R (↥c.support → R) :=
  Submodule.pi Set.univ (fun j => R ∙ c j)

/-- Quotient of a filtration step by its predecessor. -/
abbrev GradedPiece (c : Chains R X m) (s : Finset ℕ) (e : ℕ) :=
  (layers c (insert e s)) ⧸ (layers c s).comap (layers c (insert e s)).subtype

/-- The injectivity part of cap duality, expressed on cocycles. -/
def Dualizing (A : X.Subcomplex) (c : Chains K X m) : Prop :=
  ∀ d ≤ m, ∀ a : cocycles K X d, cap A c d a = 0 → a ∈ coboundaries K X d

/-- Sums of absolute cohomology dimensions through the degree m. -/
def bettiSum (K : Type v) [Field K] (X : SSet.{u}) (m ε : ℕ) :=
  ∑ d ∈ degrees m ε, finrank K (Cohomology K X d)

/-- Change from integral to field coefficients. -/
def extend (K : Type v) [Field K] : Chains ℤ X m →+ Chains K X m :=
  Finsupp.mapRange.addMonoidHom (Int.castRingHom K).toAddMonoidHom

/-- Relative ℓ¹-mass with integer coefficients. -/
def mass (A : X.Subcomplex) (c : Chains ℤ X m) : ℕ :=
  ∑ x ∈ relativeSupport A c, (c x).natAbs

def integralVolume (A : X.Subcomplex) (α : homology ℤ A m) : ℕ :=
  sInf { n | ∃ c : Chains ℤ X m, RelativeCycle A c ∧ (relations ℤ A m).mkQ c = α.val ∧
    mass A c = n }

/-- The subcomplex of singular simplices that factor through the subspace. -/
def singularPair {Y : Type u} [TopologicalSpace Y] (B : Set Y) :
    (TopCat.toSSet.obj (TopCat.of Y)).Subcomplex :=
  SSet.Subcomplex.range (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal B)))

/-- The truncated cohomological Euler characteristic. -/
def euler (K : Type v) [Field K] (X : SSet.{u}) (m : ℕ) : ℤ :=
  (bettiSum K X m 0 : ℤ) - bettiSum K X m 1

end

/-- Successive front-face caps of strictly positive even degrees. -/
inductive CapPath (R : Type v) [CommRing R] (A : X.Subcomplex) :
    ℕ → {m n : ℕ} → homology R A m → homology R A n → Prop where
  | nil {m : ℕ} (α : homology R A m) : CapPath R A 0 α α
  | cons {s m n d : ℕ} {α : homology R A m} {β : homology R A (m-d)}
      {γ : homology R A n} (hd : 0 < d) (he : d % 2 = 0) (h : d ≤ m)
      (a : cocycles R X d) (hb : cap A (representative A α) d a = β.val)
      (tail : CapPath R A s β γ) : CapPath R A (s+1) α γ

/-- The cohomology class of a is killed by some positive integer. -/
def Torsion (a : cocycles ℤ X 2) : Prop :=
  ∃ k : ℤ, 0 < k ∧ k • a.val ∈ exacts ℤ X 2

def chainMass (N : RingSeminorm R) (A : X.Subcomplex) (c : Chains R X m) : ℝ :=
  ∑ x ∈ relativeSupport A c, N (c x)

def measuredVolume (N : RingSeminorm R) (A : X.Subcomplex) (α : homology R A m) : ℝ :=
  sInf { t | ∃ c : Chains R X m, RelativeCycle A c ∧ (relations R A m).mkQ c = α.val ∧
    chainMass N A c = t }

/-- A list of expected evaluation bounds for successive random caps.
Representatives in each step can be sampled on a different probability space. -/
inductive AveragedPath (N : RingSeminorm R) (A : X.Subcomplex) :
    List ℝ → {m n : ℕ} → homology R A m → homology R A n → Prop where
  | nil {m : ℕ} (α : homology R A m) : AveragedPath N A [] α α
  | cons {ls : List ℝ} {m n d : ℕ} {α : homology R A m} {β : homology R A (m-d)}
      {γ : homology R A n} (h : d ≤ m) (L : ℝ) (hL : 0 ≤ L)
      {Ω : Type w} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (a : Ω → cocycles R X d)
      (hc : ∀ t, cap A (representative A α) d (a t) = β.val)
      (hi : ∀ x, Integrable (fun t => N ((a t).val x)) μ)
      (he : ∀ x, ∫ t, N ((a t).val x) ∂μ ≤ L)
      (tail : AveragedPath N A ls β γ) : AveragedPath N A (L::ls) α γ

/-- Iterated caps by reductions of integral torsion classes in degree two. -/
inductive TorsionPath (R : Type v) [CommRing R] (A : X.Subcomplex) :
    ℕ → {m n : ℕ} → homology R A m → homology R A n → Prop where
  | nil {m : ℕ} (α : homology R A m) : TorsionPath R A 0 α α
  | cons {s m n : ℕ} {α : homology R A m} {β : homology R A (m-2)}
      {γ : homology R A n} (h : 2 ≤ m)
      (a : cocycles ℤ X 2) (ha : Torsion a) (b : cocycles R X 2)
      (hb : ∀ x, b.val x = (a.val x : R)) (hf : cap A (representative A α) 2 b = β.val)
      (tail : TorsionPath R A s β γ) : TorsionPath R A (s+1) α γ

variable {p : ℕ} [Fact p.Prime]

/-- Successive positive even caps along a coefficient map from the p-adic integers. -/
inductive PadicPath (φ : ℤ_[p] →+* R) (A : X.Subcomplex) :
    ℕ → {m n : ℕ} → homology R A m → homology R A n → Prop where
  | nil {m : ℕ} (α : homology R A m) : PadicPath φ A 0 α α
  | cons {s m n d : ℕ} {α : homology R A m} {β : homology R A (m-d)}
      {γ : homology R A n} (hd : 0 < d) (he : d % 2 = 0) (h : d ≤ m)
      (a : cocycles ℤ_[p] X d) (b : cocycles R X d) (hb : ∀ x, b.val x = φ (a.val x))
      (hf : cap A (representative A α) d b = β.val)
      (tail : PadicPath φ A s β γ) : PadicPath φ A (s+1) α γ

/-- Alexander–Whitney cup formula on absolute cocycles. -/
def Cup (a : cocycles R X d) (b : cocycles R X e) (u : cocycles R X (d+e)) : Prop :=
  ∀ x, u.val x = a.val (front d x) * b.val (back e x)

/-- Caps written with the complementary degree explicitly to avoid casts in
associativity, always used subject to d+q = m. -/
def evalCap (A : X.Subcomplex) (c : Chains R X m) (a : cocycles R X d) (q : ℕ) :
    ModBoundaries R A q :=
  readBack A c q (word c d a)

/-- The cocycle is a nonempty cup product of s factors, each of positive even degree. -/
inductive EvenProduct (R : Type v) [CommRing R] (X : SSet.{u}) :
    ℕ → {d : ℕ} → cocycles R X d → Prop where
  | one {d : ℕ} (a : cocycles R X d) (hd : 0 < d) (he : d % 2 = 0) : EvenProduct R X 1 a
  | cons {s d e : ℕ} (a : cocycles R X d) (hd : 0 < d) (he : d % 2 = 0)
      {b : cocycles R X e} (tail : EvenProduct R X s b)
      {u : cocycles R X (d+e)} (hu : Cup a b u) : EvenProduct R X (s+1) u

def bettiMax (K : Type v) [Field K] (X : SSet.{u}) (m : ℕ) :=
  max (bettiSum K X m 0) (bettiSum K X m 1)

def divisible (A : X.Subcomplex) (c : Chains ℤ X m) (p : ℕ) :=
  (relativeSupport A c).filter (fun x => (p:ℤ) ∣ c x)

end
end CapVolume
