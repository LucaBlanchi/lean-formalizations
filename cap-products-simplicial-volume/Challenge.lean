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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
@[expose] public section
open Finset Module MeasureTheory
attribute [-instance] InnerProductSpace.toNormedSpace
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

/-- The cap formula induces a linear map on absolute cohomology with values
in relative homology. It has the stated image for every representative. -/
theorem cap_descends (A : X.Subcomplex) (α : homology R A m) (d : ℕ) (hd : d ≤ m) :
    ∃ f : Cohomology R X d →ₗ[R] homology R A (m-d),
      (∀ c : Chains R X m, (relations R A m).mkQ c = α.val →
        ∀ a : cocycles R X d, (f ((coboundaries R X d).mkQ a)).val = cap A c d a) ∧
      f.range.map (homology R A (m-d)).subtype = capImage A α d := by sorry

/-- Lemma 2.1, filtration and epimorphisms. The finite set s indexes any
earlier degrees of the same parity. For the standard filtration take all
such degrees below e. -/
theorem ring_filtration (A : X.Subcomplex) (α : homology R A m) (c : Chains R X m)
    (hc : RelativeCycle A c) (hα : (relations R A m).mkQ c = α.val)
    (s : Finset ℕ) (e : ℕ) (he : e ≤ m) (h : ∀ i ∈ s, i < e ∧ i % 2 = e % 2) :
    layers c ∅ = ⊥ ∧ layers c s ≤ layers c (insert e s) ∧
      layers c (insert e s) ≤ weighted c ∧
      ∃ f : GradedPiece c s e →ₗ[R] capImage A α e, Function.Surjective f := by sorry

/-- Theorem 1.1, homology class assertion. Each cap image has finite
dimension. The larger of the two parity sums of the ranks is bounded by
the least relative support size of a representative. -/
theorem parity_bound (A : X.Subcomplex) (α : homology K A m) :
    (∀ d ≤ m, FiniteDimensional K (capImage A α d)) ∧
    max (total A α 0) (total A α 1) ≤ volume A α := by sorry

/-- The singular cohomological Betti estimate for a relative class with
injective cap products (the part of duality used for manifolds). -/
theorem singular_betti {Y : Type u} [TopologicalSpace Y] (B : Set Y)
    (α : homology K (singularPair B) m)
    (hd : Dualizing (singularPair B) (representative (singularPair B) α)) :
    let S := TopCat.toSSet.obj (TopCat.of Y)
    (∀ d ≤ m, FiniteDimensional K (Cohomology K S d)) ∧
    max (bettiSum K S m 0) (bettiSum K S m 1) ≤ volume (singularPair B) α := by sorry

/-- Integral simplicial volume estimate for a singular homology class whose
image over K induces injective cap products. The Euler sum is through degree m. -/
theorem integral_euler (K : Type v) [Field K] {Y : Type u} [TopologicalSpace Y] (B : Set Y)
    (α : homology ℤ (singularPair B) m)
    (hd : Dualizing (singularPair B) (extend K (representative (singularPair B) α))) :
    let S := TopCat.toSSet.obj (TopCat.of Y)
    (∀ d ≤ m, FiniteDimensional K (Cohomology K S d)) ∧
    max (bettiSum K S m 0) (bettiSum K S m 1) ≤ integralVolume (singularPair B) α ∧
    (euler K S m).natAbs ≤ integralVolume (singularPair B) α := by sorry

/-- The length inequality in Lemma 2.1, for composition length (possibly infinite). -/
theorem ring_length (A : X.Subcomplex) (α : homology R A m) (c : Chains R X m)
    (hc : RelativeCycle A c) (hα : (relations R A m).mkQ c = α.val) (ε : ℕ) :
    ∑ d ∈ degrees m ε, Module.length R (capImage A α d) ≤
      ∑ j : c.support, Module.length R (R ∙ c j) := by sorry

/-- Proposition 3.1 for successive caps. It suffices that each random
representative gives the same cap class at its step. -/
theorem averaging {n : ℕ} (N : RingSeminorm R) (A : X.Subcomplex)
    (ls : List ℝ) (α : homology R A m) (γ : homology R A n)
    (p : AveragedPath.{u,v,w} N A ls α γ) :
    measuredVolume N A γ ≤ ls.prod * measuredVolume N A α := by sorry

/-- Corollary 3.2, finite rings, after clearing denominators. -/
theorem finite_shortening {n : ℕ} [Fintype R] (A : X.Subcomplex) (s : ℕ)
    (α : homology R A m) (γ : homology R A n) (p : CapPath R A s α γ) :
    Fintype.card R ^ s * volume A γ ≤ (Fintype.card R - 1) ^ s * volume A α := by sorry

/-- In particular, a nonzero iterated cap over a two-element ring forces
at least 2^s simplices in the support. -/
theorem exponential {n : ℕ} [Fintype R] (hq : Fintype.card R = 2)
    (A : X.Subcomplex) (s : ℕ) (α : homology R A m) (γ : homology R A n)
    (p : CapPath R A s α γ) (hγ : γ ≠ 0) : 2 ^ s ≤ volume A α := by sorry

/-- Proposition 3.3 for all normalized ring seminorms, and for support. -/
theorem torsion_shortening {n : ℕ} (N : RingSeminorm R) (hN : N 1 = 1)
    (A : X.Subcomplex) (α : homology R A m) (γ : homology R A n)
    (s : ℕ) (p : TorsionPath R A s α γ) :
    2 ^ s * measuredVolume N A γ ≤ measuredVolume N A α ∧
    2 ^ s * volume A γ ≤ volume A α := by sorry

/-- Corollary 3.4, combining the estimates on a finite field. -/
theorem combined {n : ℕ} [Fintype K] (A : X.Subcomplex) (s : ℕ)
    (α : homology K A m) (γ : homology K A n) (p : CapPath K A s α γ) :
    Fintype.card K ^ s * max (total A γ 0) (total A γ 1) ≤
      (Fintype.card K - 1) ^ s * volume A α := by sorry

/-- Corollary 3.2 over the p-adic integers. -/
theorem padic_integers {n p : ℕ} [Fact p.Prime] (A : X.Subcomplex)
    (s : ℕ) (α : homology ℤ_[p] A m) (γ : homology ℤ_[p] A n)
    (path : CapPath ℤ_[p] A s α γ) :
    let N := normRingSeminorm ℤ_[p]
    ((p:ℝ)+1) ^ s * measuredVolume N A γ ≤ (p:ℝ) ^ s * measuredVolume N A α := by sorry

/-- Corollary 3.2 over the p-adic field, using integral cochain representatives. -/
theorem padic_field {n p : ℕ} [Fact p.Prime] (A : X.Subcomplex)
    (s : ℕ) (α : homology ℚ_[p] A m) (γ : homology ℚ_[p] A n)
    (path : PadicPath (PadicInt.Coe.ringHom (p := p)) A s α γ) :
    let N := normRingSeminorm ℚ_[p]
    ((p:ℝ)+1) ^ s * measuredVolume N A γ ≤ (p:ℝ) ^ s * measuredVolume N A α := by sorry

/-- The nonempty cup products in Corollary 3.2 induce the successive caps
used above. This also applies to the combined statement in Corollary 3.4. -/
theorem cup_to_caps {d : ℕ} (A : X.Subcomplex) (α : homology R A m)
    (s : ℕ) (u : cocycles R X d) (hp : EvenProduct R X s u) (hd : d ≤ m) :
    ∃ γ : homology R A (m-d), cap A (representative A α) d u = γ.val ∧ CapPath R A s α γ := by sorry

/-- Corollary 2.2, prime divisors. Injectivity is assumed after reduction. -/
theorem prime_bound (A : X.Subcomplex) (c : Chains ℤ X m) (hc : RelativeCycle A c)
    (p : ℕ) [Fact p.Prime] (hd : Dualizing A (extend (ZMod p) c)) :
    (divisible A c p).card + bettiMax (ZMod p) X m ≤ (relativeSupport A c).card := by sorry

/-- Corollary 2.2, equality case. The hypotheses on all prime reductions are
the consequences of duality and universal coefficients used in the paper. -/
theorem extremal (A : X.Subcomplex) (α : homology ℤ A m)
    (c : Chains ℤ X m) (hα : (relations ℤ A m).mkQ c = α.val)
    (hd : ∀ (p : ℕ) [Fact p.Prime], Dualizing A (extend (ZMod p) c))
    (h : ∀ (p : ℕ) [Fact p.Prime], (relativeSupport A c).card ≤ bettiMax (ZMod p) X m) :
    (∀ x ∈ relativeSupport A c, c x = 1 ∨ c x = -1) ∧
    integralVolume A α = (relativeSupport A c).card ∧ volume A α = (relativeSupport A c).card := by sorry

/-- The rounding refinement following Corollary 3.4 for an absolute cap
class of positive even dimension over the two-element field. -/
theorem even_rounding {n : ℕ} (s : ℕ) (α : homology (ZMod 2) (⊥ : X.Subcomplex) m)
    (γ : homology (ZMod 2) (⊥ : X.Subcomplex) n) (p : CapPath (ZMod 2) ⊥ s α γ)
    (hn : 0 < n) (he : n % 2 = 0) :
    let b := max (total ⊥ γ 0) (total ⊥ γ 1)
    2 ^ s * (b + b % 2) ≤ volume ⊥ α := by sorry
end
end CapVolume
section
open scoped Simplicial
open Finset
namespace CapVolume
noncomputable section
universe u v w
variable {X : SSet.{u}} {R : Type v} [CommRing R] {K : Type v} [Field K]
  {V : Type w} [AddCommGroup V] [Module R V] {t m n d e q : ℕ}
section
open CategoryTheory
variable {Y : SSet.{u}} {N D s : ℕ}

/-- Evaluation of j copies of a on consecutive D-faces starting at vertex 0. -/
def blocks (a : cocycles R X D) (j : ℕ) (x : X _⦋m⦌) : R :=
  ∏ l ∈ range j, a.val (X.map (segment D m (l*D)).op x)

/-- Integration along the fibre, written as evaluation on lifted simplices.
The base has dimension N - sD. -/
def Fibre (a : cocycles K X D) (f : X ⟶ Y)
    (α : homology K (⊥ : X.Subcomplex) N)
    (β : homology K (⊥ : Y.Subcomplex) (N-s*D)) : Prop :=
  let c := representative ⊥ α
  ∑ j : c.support, (c j * blocks a s j.val) •
    classOf K ⊥ (f.app _ (back (N-s*D) j.val)) = β.val

/-- Linear independence in each complementary degree N−q of the Leray–Hirsch
summands generated by powers of a through exponent s. -/
def Leray (a : cocycles K X D) (f : X ⟶ Y) (N s : ℕ) : Prop :=
  ∀ q ≤ N, ∀ I : Finset ℕ,
    (∀ j ∈ I, j ≤ s ∧ q ≤ N-j*D ∧ N-j*D-q ≤ N-s*D) →
    ∀ b : (j : I) → cocycles K Y (N-j.val*D-q),
      (fun x : X _⦋N-q⦌ => ∑ j : I, blocks a j.val x *
        (b j).val (f.app _ (back (N-j.val*D-q) x))) ∈ exacts K X (N-q) →
      ∀ j, b j ∈ coboundaries K Y (N-j.val*D-q)
end

/-- A rank-t local system in vertex frames. Transports in a simplex are
functorial in endpoints and natural under every simplicial operator. Only
indices 0 through the dimension are used in chain operations. -/
structure Transport (X : SSet.{u}) (R : Type v) [CommRing R] (t : ℕ) where
  go : ∀ {n}, X _⦋n⦌ → ℕ → ℕ → (Fin t → R) →ₗ[R] (Fin t → R)
  ident : ∀ {n} (x : X _⦋n⦌) i a, go x i i a = a
  trans : ∀ {n} (x : X _⦋n⦌) i j k a, go x j k (go x i j a) = go x i k a
  natural : ∀ {m n} (x : X _⦋n⦌) (f : ⦋m⦌ ⟶ ⦋n⦌) (i j : Fin (m+1)),
    go (X.map f.op x) i.val j.val = go x (f.toOrderHom i).val (f.toOrderHom j).val
namespace Transport
variable (S : Transport X R t)

/-- Vertex carrying the coefficient of face i. -/
def start (i : ℕ) := if i = 0 then 1 else 0
def diff (d : ℕ) : (X _⦋d⦌ → Fin t → R) →ₗ[R] (X _⦋d+1⦌ → Fin t → R) where
  toFun := fun a x => ∑ i ∈ range (d+2), (-1:R)^i • S.go x (start i) 0 (a (face i x))
  map_add' := by intros; funext x; simp [map_add, smul_add, sum_add_distrib]
  map_smul' := by
    intro r a
    funext x
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_sum, smul_comm _ r]
abbrev LocalChains (X : SSet.{u}) (R : Type v) (t q : ℕ) [CommRing R] :=
  X _⦋q⦌ →₀ (Fin t → R)
def edge (x : X _⦋q+1⦌) : (Fin t → R) →ₗ[R] LocalChains X R t q :=
  ∑ i ∈ range (q+2), (-1:R)^i • ((Finsupp.lsingle (face i x)).comp (S.go x 0 (start i)))
def localSub (R : Type v) [CommRing R] (t : ℕ) (A : X.Subcomplex) (q : ℕ) :
    Submodule R (LocalChains X R t q) :=
  Submodule.span R {c | ∃ x ∈ A.obj _, ∃ v, c = Finsupp.single x v}
def rel (A : X.Subcomplex) (q : ℕ) : Submodule R (LocalChains X R t q) :=
  localSub R t A q ⊔ LinearMap.range (Finsupp.lsum R (S.edge (q := q)))
abbrev Target (A : X.Subcomplex) (q : ℕ) := LocalChains X R t q ⧸ S.rel A q
def cls (A : X.Subcomplex) (x : X _⦋q⦌) : (Fin t → R) →ₗ[R] S.Target A q :=
  (S.rel A q).mkQ.comp (Finsupp.lsingle x)
def eval (c : Chains R X m) (d : ℕ) : (S.diff d).ker →ₗ[R] (↥c.support → Fin t → R) where
  toFun := fun a j => c j • a.val (front d j.val)
  map_add' := by intros; funext j; simp [smul_add]
  map_smul' := by intro r a; funext j; exact smul_comm (c j) r (a.val (front d j.val))
def read (A : X.Subcomplex) (c : Chains R X m) (q : ℕ) :
    (↥c.support → Fin t → R) →ₗ[R] S.Target A q where
  toFun := fun w => ∑ j : c.support, S.cls A (back q j.val) (S.go j.val 0 (m-q) (w j))
  map_add' := by intros; simp [sum_add_distrib]
  map_smul' := by intros; simp [smul_sum]
def capL (A : X.Subcomplex) (c : Chains R X m) (d : ℕ) :
    (S.diff d).ker →ₗ[R] S.Target A (m-d) :=
  (S.read A c (m-d)).comp (S.eval c d)
def image (A : X.Subcomplex) (α : homology R A m) (d : ℕ) :=
  (S.capL A (representative A α) d).range
def localCycles (A : X.Subcomplex) : (q : ℕ) → Submodule R (LocalChains X R t q) := fun q => match q with
  | 0 => ⊤
  | q+1 => (localSub R t A q).comap (Finsupp.lsum R (S.edge (q := q)))
def localHomology (A : X.Subcomplex) (q : ℕ) : Submodule R (S.Target A q) :=
  (S.localCycles A q).map (S.rel A q).mkQ
def localExacts : (d : ℕ) → Submodule R (X _⦋d⦌ → Fin t → R) := fun d => match d with
  | 0 => ⊥
  | d+1 => (S.diff d).range
def localCob (d : ℕ) := (S.localExacts d).comap (S.diff d).ker.subtype
abbrev LocalCohomology (d : ℕ) := (S.diff d).ker ⧸ S.localCob d
end Transport
open scoped ENNReal

/-- An additive length on algebraic left modules. In the applications to
crossed products it is extended von Neumann dimension. -/
structure Dimension (D : Type u) [Ring D] where
  size : ∀ (M : Type u) [AddCommGroup M] [Module D M], ℝ≥0∞
  null : ∀ (M : Type u) [AddCommGroup M] [Module D M], Subsingleton M → size M = 0
  add : ∀ {A B C : Type u} [AddCommGroup A] [Module D A]
    [AddCommGroup B] [Module D B] [AddCommGroup C] [Module D C]
    (i : A →ₗ[D] B) (p : B →ₗ[D] C), Function.Injective i → Function.Surjective p →
    Function.Exact i p → size B = size A + size C
end
end CapVolume
end
section
open scoped Simplicial ENNReal
open Finset MeasureTheory
namespace CapVolume
noncomputable section
universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {D : Type u} [Ring D]
  {Γ : Type u} [Group Γ] {Ω : Type u} [MeasurableSpace Ω]
  {m n d q : ℕ}

/-- A simplicial action preserving A, with a representation by units.
In the intended application X is the lifted space and ρ is the canonical
map of deck transformations into a crossed product. -/
structure Deck (A : X.Subcomplex) (Γ : Type u) [Group Γ] (D : Type u) [Ring D] where
  act : ∀ {d}, Γ → X _⦋d⦌ → X _⦋d⦌
  one : ∀ {d} (x : X _⦋d⦌), act 1 x = x
  mul : ∀ {d} (g h : Γ) (x : X _⦋d⦌), act (g*h) x = act g (act h x)
  natural : ∀ {m n} (g : Γ) (x : X _⦋n⦌) (f : ⦋m⦌ ⟶ ⦋n⦌),
    X.map f.op (act g x) = act g (X.map f.op x)
  preserves : ∀ {d} (g : Γ) (x : X _⦋d⦌), x ∈ A.obj _ → act g x ∈ A.obj _
  ρ : Γ →* Dˣ
namespace Deck
variable (G : Deck A Γ D)
abbrev Ch (D : Type u) [Ring D] (X : SSet.{u}) (d : ℕ) := X _⦋d⦌ →₀ D

/-- Boundary with coefficients in the lifted complex. -/
def edge (x : X _⦋n+1⦌) (r : D) : Ch D X n :=
  ∑ i ∈ range (n+2), (-1:ℤ)^i • Finsupp.single (face i x) r

/-- Conjugate balance on the source, over the integers. -/
def source (n : ℕ) : Submodule ℤ (Ch D X n) :=
  Submodule.span ℤ {c | ∃ x ∈ A.obj _, ∃ r, c = Finsupp.single x r} ⊔
    Submodule.span ℤ {c | ∃ g : Γ, ∃ x r, c = Finsupp.single (G.act g x) r -
      Finsupp.single x ((G.ρ g⁻¹ : Dˣ).val * r * (G.ρ g).val)}
def homologous (c b : Ch D X m) : Prop :=
  c-b ∈ G.source m ⊔ Submodule.span ℤ {z | ∃ x r, z = edge (n := m) x r}
def isCycle : {m : ℕ} → Ch D X m → Prop := fun {m} c => match m, c with
  | Nat.zero, _ => True
  | n+1, c => ∑ j : c.support, edge j.val (c j) ∈ G.source n

/-- Target tensor relations use ordinary right multiplication, so
the quotient of chains by relative boundaries is a left D-module. -/
def targetRel (n : ℕ) : Submodule D (Ch D X n) :=
  (Submodule.span D {c | ∃ x ∈ A.obj _, ∃ r, c = Finsupp.single x r} ⊔
    Submodule.span D {c | ∃ g : Γ, ∃ x r, c = Finsupp.single (G.act g x) r -
      Finsupp.single x (r * (G.ρ g).val)}) ⊔
      Submodule.span D {z | ∃ x r, z = edge (n := n) x r}
abbrev Output (q : ℕ) := Ch D X q ⧸ G.targetRel q
def cls (x : X _⦋q⦌) : D →ₗ[D] G.Output q :=
  (G.targetRel q).mkQ.comp (Finsupp.lsingle x)
def coc (d : ℕ) : Submodule D (X _⦋d⦌ → D) where
  carrier := {a | Closed ℤ a ∧ ∀ g x, a (G.act g x) = a x * (G.ρ g⁻¹).val}
  zero_mem' := by constructor; · intro x; simp
                  · intro g x; simp
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    constructor
    · intro x
      simp only [Pi.add_apply, smul_add, sum_add_distrib, ha x, hb x, zero_add]
    · intro g x
      simp only [Pi.add_apply, ha', hb', add_mul]
  smul_mem' := by
    rintro r a ⟨ha, ha'⟩
    constructor
    · intro x
      simp only [Pi.smul_apply, smul_comm _ r, ← smul_sum, ha x, smul_zero]
    · intro g x
      simp only [Pi.smul_apply, ha', smul_eq_mul, mul_assoc]
def eval (c : Ch D X m) (d : ℕ) : G.coc d →ₗ[D] (↥c.support → D) where
  toFun := fun a j => a.val (front d j.val) * c j
  map_add' := by intros; funext; simp [add_mul]
  map_smul' := by intros; funext; simp [mul_assoc]
def read (c : Ch D X m) (q : ℕ) : (↥c.support → D) →ₗ[D] G.Output q where
  toFun := fun w => ∑ j : c.support, G.cls (back q j.val) (w j)
  map_add' := by intros; simp [sum_add_distrib]
  map_smul' := by intros; simp only [Pi.smul_apply, RingHom.id_apply, map_smul, smul_sum]
def cap (c : Ch D X m) (d : ℕ) : G.coc d →ₗ[D] G.Output (m-d) :=
  (G.read c (m-d)).comp (G.eval c d)
def parity (L : Dimension D) (b : Ch D X m) (ε : ℕ) :=
  ∑ d ∈ degrees m ε, L.size (G.cap b d).range

/-- The integral chain is a cycle modulo the subcomplex and changes of lift. -/
def BaseCycle (G : Deck A Γ D) : {m : ℕ} → Chains ℤ X m → Prop := fun {m} b =>
  match m, b with
  | Nat.zero, _ => True
  | n+1, b => b.sum (fun x z => z • boundary ℤ x) ∈ subchains ℤ A n ⊔
      Submodule.span ℤ {z | ∃ g : Γ, ∃ x r, z = Finsupp.single (G.act g x) r - Finsupp.single x r}
def realCoeff (f : SimpleFunc Ω ℤ) := f.map (fun k : ℤ => (k : ℝ))
def projector (f : SimpleFunc Ω ℤ) :=
  f.map (fun k : ℤ => if k = 0 then (0 : ℝ) else 1)

/-- The only trace normalization needed on the function algebra.
The map need not be injective, so passing through a.e. classes is allowed. -/
def TraceLaw (L : Dimension D) (μ : Measure Ω) (ι : SimpleFunc Ω ℝ →+* D) :=
  ∀ f : SimpleFunc Ω ℤ, L.size ↥(D ∙ ι (projector f)) = μ {x | f x ≠ 0}
def supportCost (μ : Measure Ω) (f : SimpleFunc Ω ℤ) := μ {x | f x ≠ 0}
def integralCost (μ : Measure Ω) (f : SimpleFunc Ω ℤ) :=
  ∫⁻ x, ((f x).natAbs : ℝ≥0∞) ∂μ

/-- Coboundaries of equivariant cochains in the lifted complex. -/
def exacts : (d : ℕ) → Submodule D (X _⦋d⦌ → D) := fun d => match d with
  | 0 => ⊥
  | d+1 => {
      carrier := {a | ∃ b : X _⦋d⦌ → D,
        (∀ g x, b (G.act g x) = b x * (G.ρ g⁻¹).val) ∧ δ ℤ b = a}
      zero_mem' := by
        refine ⟨0, ?_, ?_⟩
        · intros; simp
        · funext x; simp [δ]
      add_mem' := by
        rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
        refine ⟨a+b, ?_, ?_⟩
        · intro g x; simp only [Pi.add_apply, ha, hb, add_mul]
        · funext x; simp only [δ, Pi.add_apply, smul_add, sum_add_distrib]
      smul_mem' := by
        rintro r _ ⟨a,ha,rfl⟩
        refine ⟨r • a, ?_, ?_⟩
        · intro g x; simp only [Pi.smul_apply, ha, smul_eq_mul, mul_assoc]
        · funext x; simp only [δ, Pi.smul_apply, smul_comm _ r, smul_sum]
    }
def cob (d : ℕ) := (G.exacts d).comap (G.coc d).subtype
abbrev Coh (d : ℕ) := G.coc d ⧸ G.cob d
def Dual (b : Ch D X m) := ∀ d ≤ m, ∀ a : G.coc d,
  G.cap b d a = 0 → a ∈ G.cob d
def betti (L : Dimension D) (m ε : ℕ) := ∑ d ∈ degrees m ε, L.size (G.Coh d)

/-- A measurable probability action and the function-algebra part of the
crossed product. Bounded integer functions are represented by simple
functions and zero a.e. representatives are killed. -/
structure Crossed (μ : Measure Ω) where
  act : Γ → Ω → Ω
  one : ∀ x, act 1 x = x
  mul : ∀ g h x, act (g*h) x = act g (act h x)
  pmp : ∀ g, MeasurePreserving (act g) μ μ
  ι : SimpleFunc Ω ℝ →+* D
  ae : ∀ f : SimpleFunc Ω ℤ, (∀ᵐ x ∂μ, f x = 0) → ι (realCoeff f) = 0
  equiv : ∀ g (f : SimpleFunc Ω ℤ), ι (realCoeff (f.comp (act g) (pmp g).measurable)) =
    (G.ρ g⁻¹).val * ι (realCoeff f) * (G.ρ g).val
variable {μ : Measure Ω}
namespace Crossed
variable {G : Deck A Γ D} (P : G.Crossed μ)
def rel (n : ℕ) : Submodule ℤ (Ch (SimpleFunc Ω ℤ) X n) :=
  (Submodule.span ℤ {c | ∃ x ∈ A.obj _, ∃ r, c = Finsupp.single x r} ⊔
    Submodule.span ℤ {c | ∃ g : Γ, ∃ x, ∃ r : SimpleFunc Ω ℤ,
      c = Finsupp.single (G.act g x) r -
      Finsupp.single x (r.comp (P.act g) (P.pmp g).measurable)}) ⊔
    Submodule.span ℤ {c | ∃ x, ∃ r : SimpleFunc Ω ℤ, (∀ᵐ ω ∂μ, r ω = 0) ∧ c = Finsupp.single x r}
def isCycle : {m : ℕ} → Ch (SimpleFunc Ω ℤ) X m → Prop := fun {m} c => match m, c with
  | Nat.zero, _ => True
  | n+1, c => c.sum edge ∈ P.rel n
def constant : ℤ →+ SimpleFunc Ω ℤ where
  toFun := SimpleFunc.const Ω
  map_zero' := rfl
  map_add' := by intros; rfl
def represents (c : Ch (SimpleFunc Ω ℤ) X m) (b : Chains ℤ X m) : Prop :=
  c - Finsupp.mapRange.addMonoidHom constant b ∈ P.rel m ⊔
    Submodule.span ℤ {z | ∃ x r, z = edge (n := m) x r}
def massInf (b : Chains ℤ X m) (cost : SimpleFunc Ω ℤ → ℝ≥0∞) :=
  sInf {r | ∃ c : Ch (SimpleFunc Ω ℤ) X m, P.isCycle c ∧ P.represents c b ∧
    ∑ x ∈ c.support, cost (c x) = r}
end Crossed
def fromInt (D : Type u) [Ring D] (b : Chains ℤ X m) : Ch D X m :=
  Finsupp.mapRange.addMonoidHom (Int.castRingHom D).toAddMonoidHom b
def balanced (n : ℕ) : Submodule D (Ch D X n) :=
  Submodule.span D {c | ∃ x ∈ A.obj _, ∃ r, c = Finsupp.single x r} ⊔
    Submodule.span D {c | ∃ g : Γ, ∃ x r, c = Finsupp.single (G.act g x) r -
      Finsupp.single x (r * (G.ρ g).val)}
def bd (n : ℕ) : Ch D X (n+1) →ₗ[D] Ch D X n :=
  Finsupp.linearCombination D (fun x => edge x 1)
def cycles : (n : ℕ) → Submodule D (Ch D X n) := fun n => match n with
  | 0 => ⊤
  | n+1 => (G.balanced n).comap (bd n)
def hom (q : ℕ) := (G.cycles q).map (G.targetRel q).mkQ
end Deck
end
end CapVolume
end
section
open scoped Simplicial InnerProductSpace
open Finset Convexity
namespace CapVolume.Projective
noncomputable section
variable {n m k : ℕ}

/-- Complex projective n-space modeled by orthogonal rank-one projections. -/
abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Fin (n+1))
def proj (v : Vec n) : Vec n →L[ℂ] Vec n :=
  (⟪v,v⟫_ℂ)⁻¹ • ((innerSL ℂ v).smulRight v)
abbrev Space (n : ℕ) := {P : Vec n →L[ℂ] Vec n // ∃ v, v ≠ 0 ∧ proj v = P}
abbrev singular (n : ℕ) := TopCat.toSSet.obj (TopCat.of (Space n))
end
end CapVolume.Projective
end
attribute [instance] InnerProductSpace.toNormedSpace
section
noncomputable section
namespace CapVolume.Trace
open Finset
open scoped ENNReal InnerProductSpace Classical
universe u
variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : VonNeumannAlgebra H} {B : VonNeumannAlgebra K} {ξ : H} {η : K}
  {m n k : ℕ} {D : Type u} [Ring D]
abbrev Mat (D : Type u) (n m : ℕ) := Fin n → Fin m → D
abbrev Alg (A : VonNeumannAlgebra H) := ↥A.toStarSubalgebra
def row (a : Mat D n m) : (Fin n → D) →ₗ[D] (Fin m → D) where
  toFun x j := ∑ i, x i * a i j
  map_add' x y := by ext j;simp [add_mul,sum_add_distrib]
  map_smul' r x := by ext j;simp [mul_assoc,mul_sum]
def lift {E : Type u} [Ring E] (f : D →+* E) (a : Mat D n m) : Mat E n m :=
  fun i j => f (a i j)
def Normalized (L : Dimension (Alg A)) (ξ : H) :=
  ‖ξ‖ = 1 ∧ ∀ n : ℕ, ∀ P : Mat (Alg A) n n, (∀ i j, ∑ k, P i k * P k j = P i j) →
    L.size (row P).range = ENNReal.ofReal (∑ i, (⟪ξ,(P i i).val ξ⟫_ℂ).re)
def Preserves (f : Alg A →⋆ₐ[ℂ] Alg B) (ξ : H) (η : K) :=
  DenseRange (fun a : Alg A => a.val ξ) ∧ (∀ b : Alg B, b.val η = 0 → b = 0) ∧
  ∀ a : Alg A, ⟪η,(f a).val η⟫_ℂ = ⟪ξ,a.val ξ⟫_ℂ
abbrev V (n : ℕ) (H : Type u) [NormedAddCommGroup H] := PiLp 2 (fun _ : Fin n => H)
section
variable (a : Mat (Alg A) n m)
def col (j : Fin m) (z : H) : V n H := WithLp.toLp 2 fun i => (a i j).val z
def cols : Submodule ℂ (V n H) :=
  (Submodule.span ℂ {y | ∃ j z, y = col a j z}).topologicalClosure
instance : (cols a).HasOrthogonalProjection :=
  by have : CompleteSpace (cols a) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
     infer_instance
def proj : V n H →L[ℂ] V n H := 1 - (cols a).starProjection
end
def trKer (a : Mat (Alg A) n m) (ξ : H) :=
  ENNReal.ofReal (∑ i, (⟪ξ,proj a (PiLp.single 2 i ξ) i⟫_ℂ).re)
def dagger {E : Type u} [Star E] (a : Mat E n m) : Mat E m n :=
  fun i j => star (a j i)
def harm {E : Type u} [Star E] (a : Mat E n m) (b : Mat E m k) : Mat E m (k+n) :=
  fun i => Fin.append (b i) (dagger a i)
abbrev Coh (a : Mat D n m) (b : Mat D m k) :=
  (row b).ker ⧸ (row a).range.comap (row b).ker.subtype
abbrev Diff (D : Type u) (c : ℕ → ℕ) := ∀ d, Mat D (c d) (c (d+1))
def prev (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => c d
variable {Ω : Type u} [MeasurableSpace Ω] {X : SSet.{u}} {U : X.Subcomplex} {Γ : Type u} [Group Γ]
variable {c : ℕ → ℕ}
def prior (a : Diff D c) : ∀ d, Mat D (prev c d) (c d)
  | 0 => 0
  | d+1 => a d
def ComplexUpTo (a : Diff D c) (m : ℕ) :=
  c (m+1) = 0 ∧ ∀ d ≤ m, ∀ i j, ∑ l, prior a d i l * a d l j = 0
def l2 (a : Diff (Alg A) c) (ξ : H) (d : ℕ) :=
  trKer (harm (prior a d) (a d)) ξ
def parity (a : Diff (Alg A) c) (ξ : H) (m ε : ℕ) :=
  ∑ d ∈ degrees m ε, l2 a ξ d
def euler (c : ℕ → ℕ) (m : ℕ) : ℝ := ∑ d ∈ range (m+1), (-1:ℝ)^d * c d
def Integrates (P : SimpleFunc Ω ℝ →+* Alg B) (η : K) (μ : Measure Ω) :=
  ∀ x : SimpleFunc Ω ℤ, ENNReal.ofReal (⟪η,(P (Deck.projector x)).val η⟫_ℂ).re =
    μ {z | x z ≠ 0}
def Cellular (G : Deck U Γ (Alg B)) (a : Diff (Alg A) c)
    (f : Alg A →⋆ₐ[ℂ] Alg B) (m : ℕ) := ∀ d ≤ m,
  Nonempty (Coh (lift f.toRingHom (prior a d)) (lift f.toRingHom (a d)) ≃ₗ[Alg B] G.Coh d)
end CapVolume.Trace
end
end
open scoped Simplicial
open Finset
namespace CapVolume
noncomputable section
universe u v w
variable {X : SSet.{u}} {R : Type v} [CommRing R] {K : Type v} [Field K] {m : ℕ}

/-- Lemma 2.1 for any nonnegative additive dimension function. -/
theorem additive_length {B : Type u} [CommRing B] (L : Dimension B)
    (A : X.Subcomplex) (α : homology B A m) (c : Chains B X m)
    (hc : RelativeCycle A c) (hα : (relations B A m).mkQ c = α.val) (ε : ℕ) :
    ∑ d ∈ degrees m ε, L.size (capImage A α d) ≤ ∑ j : c.support, L.size ↥(B ∙ c j) := by sorry

/-- The twisted cap image is the image of the induced map on cohomology. -/
theorem local_descends {t : ℕ} (S : Transport X R t) (A : X.Subcomplex)
    (α : homology R A m) (d : ℕ) (hd : d ≤ m) :
    ∃ f : S.LocalCohomology d →ₗ[R] S.localHomology A (m-d),
      (∀ c : Chains R X m, (relations R A m).mkQ c = α.val →
        ∀ a : (S.diff d).ker, (f ((S.localCob d).mkQ a)).val = S.capL A c d a) ∧
      f.range.map (S.localHomology A (m-d)).subtype = S.image A α d := by sorry

/-- Proposition 2.3 for arbitrary additive length and arbitrary monodromy. -/
theorem local_additive {B : Type u} [CommRing B] {t : ℕ} (S : Transport X B t)
    (L : Dimension B) (A : X.Subcomplex) (α : homology B A m) (c : Chains B X m)
    (hc : RelativeCycle A c) (hα : (relations B A m).mkQ c = α.val) (ε : ℕ) :
    ∑ d ∈ degrees m ε, L.size (S.image A α d) ≤ t * ∑ j : c.support, L.size ↥(B ∙ c j) := by sorry

/-- Proposition 2.3 for composition length, including separate universes. -/
theorem local_length {t : ℕ} (S : Transport X R t) (A : X.Subcomplex)
    (α : homology R A m) (c : Chains R X m) (hc : RelativeCycle A c)
    (hα : (relations R A m).mkQ c = α.val) (ε : ℕ) :
    ∑ d ∈ degrees m ε, Module.length R (S.image A α d) ≤
      t * ∑ j : c.support, Module.length R (R ∙ c j) := by sorry

/-- Over fields the rank inequality involves the least relative support. -/
theorem local_field {t : ℕ} (S : Transport X K t) (A : X.Subcomplex)
    (α : homology K A m) (ε : ℕ) :
    (∀ d, FiniteDimensional K (S.image A α d)) ∧
    ∑ d ∈ degrees m ε, Module.finrank K (S.image A α d) ≤ t * volume A α := by sorry

/-- The twisted Betti consequence uses the injective part of duality. -/
theorem local_betti {t : ℕ} (S : Transport X K t) (A : X.Subcomplex)
    (α : homology K A m) (ε : ℕ)
    (h : ∀ d, d ≤ m → ∀ a : (S.diff d).ker,
      S.capL A (representative A α) d a = 0 → a ∈ S.localCob d) :
    ∑ d ∈ degrees m ε, Module.finrank K (S.LocalCohomology d) ≤ t * volume A α := by sorry

/-- Proposition 4.1. A nonzero class of exact support 2^n in top-degree
singular homology of complex projective n-space over the binary field. -/
theorem projective_volume (n : ℕ) (hn : 0 < n) :
    ∃ α : homology (ZMod 2) (⊥ : (Projective.singular n).Subcomplex) (2*n),
      α ≠ 0 ∧ volume ⊥ α = 2^n := by sorry
section
open MeasureTheory
variable {A : X.Subcomplex} {D : Type u} [Ring D]
  {Γ : Type u} [Group Γ] {Ω : Type u} [MeasurableSpace Ω]

/-- Equivariant caps use right multiplication on the target and
conjugation on the source. No injectivity of capping is needed. -/
theorem crossed_descends (G : Deck A Γ D) (b : Deck.Ch D X m) (hb : G.isCycle b)
    (d : ℕ) (hd : d ≤ m) :
    ∃ f : G.Coh d →ₗ[D] G.hom (m-d),
      (∀ c : Deck.Ch D X m, G.homologous c b →
        ∀ a : G.coc d, (f ((G.cob d).mkQ a)).val = G.cap c d a) ∧
      f.range.map (G.hom (m-d)).subtype = (G.cap b d).range := by sorry

/-- Noncommutative rank estimate before applying the trace. -/
theorem crossed_rank (G : Deck A Γ D) (L : Dimension D) (b c : Deck.Ch D X m)
    (hc : G.isCycle c) (heq : G.homologous c b) (ε : ℕ) :
    G.parity L b ε ≤ ∑ j : c.support, L.size ↥(D ∙ c j) := by sorry

/-- The measured estimate on an integral class with given lifted representative. -/
theorem measured_cap (G : Deck A Γ D) {μ : Measure Ω} (P : G.Crossed μ)
    (b : Chains ℤ X m) (L : Dimension D) (htr : Deck.TraceLaw L μ P.ι) (ε : ℕ) :
    G.parity L (Deck.fromInt D b) ε ≤ P.massInf b (Deck.supportCost μ) := by sorry

/-- Theorem 5.1, with dimension, trace and duality inputs explicit. -/
theorem measured_betti (G : Deck A Γ D) {μ : Measure Ω} [IsProbabilityMeasure μ] (P : G.Crossed μ)
    (b : Chains ℤ X m) (hb : G.BaseCycle b) (h : G.Dual (Deck.fromInt D b))
    (L : Dimension D) (htr : Deck.TraceLaw L μ P.ι) :
    max (G.betti L m 0) (G.betti L m 1) ≤ P.massInf b (Deck.supportCost μ) ∧
      P.massInf b (Deck.supportCost μ) ≤ P.massInf b (Deck.integralCost μ) ∧
      P.massInf b (Deck.integralCost μ) ≤ ∑ j ∈ b.support, ((b j).natAbs : ENNReal) := by sorry
end
open CategoryTheory

/-- Proposition 4.2 with fibre integration and the independent part
of Leray–Hirsch as inputs. Here s = k−1 and D is the fibre generator degree. -/
theorem projective_bundle {N D s i : ℕ} {Y : SSet.{u}} [Fintype K]
    (a : cocycles K X D) (f : X ⟶ Y)
    (α : homology K (⊥ : X.Subcomplex) N)
    (β : homology K (⊥ : Y.Subcomplex) (N-s*D))
    (h : s*D ≤ N) (hd : 0 < D) (he : D%2=0)
    (hc : Dualizing ⊥ (representative ⊥ α)) (hf : Fibre (s:=s) a f α β)
    (hl : Leray a f N s) (hi : i ≤ s) :
    Fintype.card K ^ s * volume ⊥ β ≤ (Fintype.card K - 1) ^ s * volume ⊥ α ∧
    Fintype.card K ^ i * ((s+1-i) * bettiMax K Y (N-s*D)) ≤
      (Fintype.card K - 1) ^ i * volume ⊥ α := by sorry

/-- The ranks in Corollary 3.4 are the ranks of cup multiplication
on cohomology under the injective part of duality. -/
theorem multiplication_rank {d e : ℕ} (A : X.Subcomplex) (α : homology K A m)
    (a : cocycles K X d) (β : homology K A (m-d)) (h : d+e ≤ m)
    (hc : cap A (representative A α) d a = β.val)
    (hd : Dualizing A (representative A α)) :
    ∃ f : Cohomology K X e →ₗ[K] Cohomology K X (d+e),
      (∀ a' : cocycles K X d, (coboundaries K X d).mkQ a' = (coboundaries K X d).mkQ a →
        ∀ (b : cocycles K X e) (u : cocycles K X (d+e)), Cup a' b u →
        f ((coboundaries K X e).mkQ b) = (coboundaries K X (d+e)).mkQ u) ∧
      Module.finrank K f.range = Module.finrank K (capImage A β e) := by sorry

/-- The universal coefficient identification over a field with its
chain-level evaluation formula. No dimension restriction. -/
theorem evaluation_duality (K : Type v) [Field K] (X : SSet.{u}) (d : ℕ) :
    ∃ E : Cohomology K X d ≃ₗ[K] (homology K (⊥ : X.Subcomplex) d →ₗ[K] K),
      ∀ a : cocycles K X d, ∀ (c : Chains K X d) (x : homology K (⊥ : X.Subcomplex) d),
      (relations K ⊥ d).mkQ c = x.val →
      E ((coboundaries K X d).mkQ a) x = Finsupp.linearCombination K a.val c := by sorry

/-- Homological form of the second assertion of Theorem 1.1. -/
theorem betti_bound (A : X.Subcomplex) (α : homology K A m)
    (hd : Dualizing A (representative A α)) :
    (∀ d ≤ m, FiniteDimensional K (homology K (⊥ : X.Subcomplex) d)) ∧
    ∀ ε, ∑ d ∈ degrees m ε, Module.finrank K (homology K (⊥ : X.Subcomplex) d) ≤ volume A α := by sorry

/-- The rank of the cup pairing, using the dual of relative homology. -/
theorem pairing_rank (A : X.Subcomplex) (α : homology K A m) (d : ℕ) (hd : d ≤ m) :
    ∃ B : Cohomology K X d →ₗ[K] ((homology K A (m-d) →ₗ[K] K) →ₗ[K] K),
      Module.finrank K B.range = Module.finrank K (capImage A α d) ∧
      (∀ l : homology K A (m-d) →ₗ[K] K,
        ∃ w : ModBoundaries K A (m-d) →ₗ[K] K, w.comp (homology K A (m-d)).subtype = l) ∧
      (∀ v : X _⦋m-d⦌ → K, Closed K v → (∀ x ∈ A.obj _, v x = 0) →
        ∃ w : ModBoundaries K A (m-d) →ₗ[K] K, ∀ x, w (classOf K A x) = v x) ∧
      ∀ (c : Chains K X m), (relations K A m).mkQ c = α.val →
      ∀ (a : cocycles K X d) (w : ModBoundaries K A (m-d) →ₗ[K] K),
      B ((coboundaries K X d).mkQ a) (w.comp (homology K A (m-d)).subtype) =
        ∑ j : c.support, (c j * a.val (front d j.val)) * w (classOf K A (back (m-d) j.val)) := by sorry

/-- Proposition 4.1. The unique nonzero mod-two class in degree 2n
has least support 2^n. Higher homology vanishes. -/
theorem projective_fundamental (n : ℕ) :
    (∃ α : homology (ZMod 2) (⊥ : (Projective.singular n).Subcomplex) (2*n),
      α ≠ 0 ∧ volume ⊥ α = 2^n ∧ ∀ β, β ≠ 0 → β = α) ∧
    ∀ m > 2*n, ∀ γ : homology (ZMod 2) (⊥ : (Projective.singular n).Subcomplex) m, γ = 0 := by sorry

/-- Poincaré duality for complex projective n-space over the binary field,
including the value of the cap isomorphism on any representatives. -/
theorem projective_duality (n d : ℕ) (h : d ≤ 2*n)
    (α : homology (ZMod 2) (⊥ : (Projective.singular n).Subcomplex) (2*n)) (p : α ≠ 0) :
    let S := Projective.singular n
    ∃ E : Cohomology (ZMod 2) S d ≃ₗ[ZMod 2] homology (ZMod 2) (⊥ : S.Subcomplex) (2*n-d),
      ∀ c : Chains (ZMod 2) S (2*n), (relations (ZMod 2) ⊥ (2*n)).mkQ c = α.val →
      ∀ a : cocycles (ZMod 2) S d, (E ((coboundaries (ZMod 2) S d).mkQ a)).val =
        cap ⊥ c d a := by sorry
namespace Relative
def coc (K : Type v) [Field K] (A : X.Subcomplex) (d : ℕ) :
    Submodule K (X _⦋d⦌ → K) where
  carrier := {a | Closed K a ∧ ∀ x ∈ A.obj _, a x = 0}
  zero_mem' := ⟨(cocycles K X d).zero_mem,fun _ _ => rfl⟩
  add_mem' := fun {a b} ha hb => ⟨(cocycles K X d).add_mem ha.1 hb.1,
    fun x hx => by simp [ha.2 _ hx,hb.2 _ hx]⟩
  smul_mem' := fun r a ha => ⟨(cocycles K X d).smul_mem r ha.1,
    fun x hx => by simp [ha.2 _ hx]⟩
def exacts (K : Type v) [Field K] (A : X.Subcomplex) :
    (d : ℕ) → Submodule K (X _⦋d⦌ → K) := fun d => match d with
  | 0 => ⊥
  | d+1 => {
      carrier := {a | ∃ b : X _⦋d⦌ → K, (∀ x ∈ A.obj _, b x = 0) ∧ δ K b = a}
      zero_mem' := by refine ⟨0,fun _ _ => rfl,?_⟩; funext x; simp [δ]
      add_mem' := by
        rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
        refine ⟨a+b, fun x hx => by simp [ha _ hx,hb _ hx],?_⟩
        funext x; simp only [δ,Pi.add_apply,smul_add,sum_add_distrib]
      smul_mem' := by
        rintro r _ ⟨a,ha,rfl⟩
        refine ⟨r • a, fun x hx => by simp [ha _ hx],?_⟩
        funext x; simp only [δ,Pi.smul_apply,smul_comm _ r,smul_sum] }
def cob (K : Type v) [Field K] (A : X.Subcomplex) (d : ℕ) :=
  (exacts K A d).comap (coc K A d).subtype
abbrev Coh (K : Type v) [Field K] (A : X.Subcomplex) (d : ℕ) := coc K A d ⧸ cob K A d
end Relative
section
open Trace MeasureTheory
open scoped ENNReal
variable {H J : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
  {A : VonNeumannAlgebra H} {B : VonNeumannAlgebra J} {ξ : H} {η : J} {c : ℕ → ℕ}
/-- Finite cohomology after changing operator algebras. Both sides
are computed by the same harmonic projection in the source. -/
theorem trace_comparison {n k : ℕ} (a : Mat (Alg A) n m) (b : Mat (Alg A) m k)
    (hz : ∀ i j, ∑ l, a i l * b l j = 0)
    {f : Alg A →⋆ₐ[ℂ] Alg B} (h : Preserves f ξ η)
    {L : Dimension (Alg B)} (hn : Normalized L η) :
    L.size (Trace.Coh (Trace.lift f.toRingHom a) (Trace.lift f.toRingHom b)) =
      trKer (harm a b) ξ ∧
    ∀ M : Dimension (Alg A), Normalized M ξ → M.size (Trace.Coh a b) = trKer (harm a b) ξ := by sorry

/-- Theorem 5.1 for any nonempty family of measured realizations of one
finite model. A singleton gives the bounds for an individual action. -/
theorem foliated {U : X.Subcomplex} {Γ : Type u} [Group Γ] (b : Chains ℤ X m)
    (a : Diff (Alg A) c) (ha : ComplexUpTo a m) {ι : Type v} [Nonempty ι]
    {Ω : ι → Type u} [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] {F : ι → Type u} [∀ i, NormedAddCommGroup (F i)]
    [∀ i, InnerProductSpace ℂ (F i)] [∀ i, CompleteSpace (F i)]
    {C : ∀ i, VonNeumannAlgebra (F i)} (G : ∀ i, Deck U Γ (Alg (C i)))
    (P : ∀ i, (G i).Crossed (μ i)) (hb : ∀ i, (G i).BaseCycle b)
    {y : ∀ i, F i} {f : ∀ i, Alg A →⋆ₐ[ℂ] Alg (C i)} {L : ∀ i, Dimension (Alg (C i))}
    (hn : ∀ i, Normalized (L i) (y i)) (h : ∀ i, Preserves (f i) ξ (y i))
    (hi : ∀ i, Integrates (P i).ι (y i) (μ i)) (hc : ∀ i, Cellular (G i) a (f i) m)
    (hd : ∀ i, (G i).Dual (Deck.fromInt (Alg (C i)) b)) :
    let S := ⨅ i, (P i).massInf b (Deck.supportCost (μ i))
    let I := ⨅ i, (P i).massInf b (Deck.integralCost (μ i))
    let M := max (Trace.parity a ξ m 0) (Trace.parity a ξ m 1)
    ENNReal.ofReal |Trace.euler c m| ≤ M ∧ M ≤ S ∧ S ≤ I ∧
      I ≤ ∑ j ∈ b.support, ((b j).natAbs : ℝ≥0∞) := by sorry
end

/-- Relative universal coefficients over a field in arbitrary dimensions. -/
theorem relative_evaluation (A : X.Subcomplex) (d : ℕ) :
    ∃ E : Relative.Coh K A d ≃ₗ[K] (homology K A d →ₗ[K] K),
      ∀ a : Relative.coc K A d, ∀ (c : Chains K X d) (x : homology K A d),
      (relations K A d).mkQ c = x.val →
      E ((Relative.cob K A d).mkQ a) x = Finsupp.linearCombination K a.val c := by sorry

/-- Rank of the absolute-relative cup pairing evaluated on the relative class. -/
theorem relative_cup_rank (A : X.Subcomplex) (α : homology K A m) (d : ℕ) (hd : d ≤ m) :
    ∃ B : Cohomology K X d →ₗ[K] (Relative.Coh K A (m-d) →ₗ[K] K),
      Module.finrank K B.range = Module.finrank K (capImage A α d) ∧
      ∀ (c : Chains K X m), (relations K A m).mkQ c = α.val →
      ∀ (a : cocycles K X d) (v : Relative.coc K A (m-d)),
      B ((coboundaries K X d).mkQ a) ((Relative.cob K A (m-d)).mkQ v) =
        ∑ j : c.support, (c j * a.val (front d j.val)) * v.val (back (m-d) j.val) := by sorry
end
end CapVolume
