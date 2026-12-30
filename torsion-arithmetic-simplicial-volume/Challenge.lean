module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Geometry.Convex.ConvexSpace.Topology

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
public import Mathlib.RingTheory.Length
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section
open Finset Module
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

end
end
end CapVolume
@[expose] public noncomputable section
namespace CapVolume.Spectrum
open Finset Matrix
open scoped Simplicial Classical
universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]
def Small (D : Matrix I J ℚ_[p]) := ∀ i j, ‖D i j‖ ≤ 1
/-- A stable diagonal form using integral row and column maps in both directions. -/
def Smith (D : Matrix I J ℚ_[p]) (z : L → ℚ_[p]) :=
  (∃ (U : Matrix L I ℚ_[p]) (V : Matrix J L ℚ_[p]), Small U ∧ Small V ∧
    ∀ i j, (U * D * V) i j = if i = j then z i else 0) ∧
  (∃ (W : Matrix I L ℚ_[p]) (T : Matrix L J ℚ_[p]), Small W ∧ Small T ∧
    ∀ i j, D i j = ∑ a, W i a * (z a * T a j))
def Mass (D : Matrix I J ℚ_[p]) (s : ℝ) :=
  ∃ (L : Type) (_ : Fintype L) (z : L → ℚ_[p]), Smith D z ∧ ∑ i, ‖z i‖ = s
def relMass {K : Type*} [CommRing K] [Norm K] (A : X.Subcomplex) (c : Chains K X m) :=
  ∑ x ∈ relativeSupport A c, ‖c x‖
def classVolume {K : Type*} [CommRing K] [Norm K] (A : X.Subcomplex)
    (α : homology K A m) :=
  sInf (Set.ofPred fun r : ℝ => ∃ c : Chains K X m, RelativeCycle A c ∧
    (relations K A m).mkQ c = α.val ∧ relMass A c = r)
abbrev Test (p : ℕ) [Fact p.Prime] (X : SSet.{u}) (d : ℕ) :=
  {a : cocycles ℚ_[p] X d // ∀ x, ‖a.val x‖ ≤ 1}
abbrev RelTest (p : ℕ) [Fact p.Prime] (A : X.Subcomplex) (q : ℕ) :=
  {b : Test p X q // ∀ x ∈ A.obj _, b.val.val x = 0}
def pairing (c : Chains ℚ_[p] X m) (a : Test p X d) (b : RelTest p A q) :=
  ∑ j : c.support, c j * a.val.val (front d j.val) * b.val.val.val (back q j.val)
def cupMatrix (α : homology ℚ_[p] A m) (a : I → Test p X d)
    (b : J → RelTest p A (m-d)) : Matrix I J ℚ_[p] :=
  Matrix.of fun i j => pairing (representative A α) (a i) (b j)
end CapVolume.Spectrum
end
@[expose] public noncomputable section
namespace CapVolume.Profile
open Finset Matrix
open scoped Simplicial Classical
universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]
  {S : Type*} [CommRing S]
abbrev Mod (p k : ℕ) := ZMod (p^k)
abbrev Parts (p B : ℕ) {r : ℕ} (t : Fin r → ℕ) :=
  (Fin B → ℤ) × ((i : Fin r) → Mod p (t i))
def Records (p : ℕ) (X : SSet.{u}) (d B : ℕ) {r : ℕ} (t : Fin r → ℕ) :=
  ∃ (i : Parts p B t →ₗ[ℤ] Cohomology ℤ X d) (j : Cohomology ℤ X d →ₗ[ℤ] Parts p B t),
    Function.LeftInverse j i
def change (φ : R →+* S) : Chains R X m →+ Chains S X m :=
  Finsupp.mapRange.addMonoidHom φ.toAddMonoidHom
def Detects (A : X.Subcomplex) (z : Chains R X m) :=
  ∀ d ≤ m, ∀ a : cocycles R X d, cap A z d a = 0 → a.val ∈ exacts R X d
abbrev embed (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
def Oriented (A : X.Subcomplex) (z : Chains ℤ_[p] X m) :=
  RelativeCycle A z ∧
  (∀ c : Chains ℤ_[p] X m, RelativeCycle A c → ∃ t : ℤ_[p],
    c - t • z ∈ relations ℤ_[p] A m) ∧
  change (embed p) z ∉ relations ℚ_[p] A m ∧
  ∀ k : ℕ, 0 < k → Detects A (change (PadicInt.toZModPow k) z)
abbrev Factors (r : ℕ → ℕ) (m ε : ℕ) :=
  Σ i : degrees m ε, (Fin (r i) ⊕ Fin (r (i.val+1)))
def exponents (r : ℕ → ℕ) (t : ∀ i, Fin (r i) → ℕ) (m ε : ℕ) (x : Factors r m ε) :=
  Sum.elim (t x.1) (t (x.1.val+1)) x.2
def freeCount (B : ℕ → ℕ) (m ε : ℕ) := ∑ d : degrees m ε, B d
def Reading (p : ℕ) (X : SSet.{u}) (m : ℕ) (B r : ℕ → ℕ) (t : ∀ i, Fin (r i) → ℕ) :=
  ∀ d ≤ m+1, Records p X d (B d) (t d)
def Represents (A : X.Subcomplex) (z : Chains ℤ_[p] X m) (c : Chains ℚ_[p] X m) :=
  c - change (embed p) z ∈ relations ℚ_[p] A m
def Costs (p : ℕ) [Fact p.Prime] (c : Chains ℚ_[p] X m) (a : c.support → ℤ) :=
  ∀ i : c.support, ‖c i‖ = (p:ℝ)^(a i)
def cutoff (l : ℕ) (a : ℤ) := ((l:ℤ)+a).toNat
def ProfileIneq (a : I → ℤ) (b : ℕ) (T : J → ℕ) (h : ℕ) :=
  ∀ l : ℕ, l * b + ∑ i, min l (T i - h) ≤ ∑ j, cutoff l (a j)
def multiplicity (A : X.Subcomplex) (m : ℕ) :=
  if A = ⊥ ∧ 0 < m ∧ m%2 = 0 then 2 else 1
def Highest (a : I → ℤ) (h : ℕ) :=
  (∀ i, a i ≤ h) ∧ (0 < h → ∃ i, a i = h)
def deepCount (T : J → ℕ) (h : ℕ) := (univ.filter (fun j => h < T j)).card
def Reduced (A : X.Subcomplex) (c : Chains R X m) :=
  ∀ i ∈ c.support, i ∉ A.obj _
def Three (p b ν h : ℕ) (T : J → ℕ) (s : ℝ) :=
  ((b:ℝ) + deepCount T h + ν*((p:ℝ)^h - h - 1) ≤ s) ∧
  ((b:ℝ) + ∑ j, (1 - ((p:ℝ)^(T j - h))⁻¹)) + ν*((p:ℝ)^h - 1 - h*(1-(p:ℝ)⁻¹)) ≤ s ∧
  (0 < h → ν * (p:ℝ)^h ≤ s)
open Spectrum
def basedMass {K : Type*} [CommRing K] [Norm K] (A : X.Subcomplex) (z : Chains K X m) :=
  sInf (Set.ofPred fun r : ℝ => ∃ c : Chains K X m, RelativeCycle A c ∧
    c-z ∈ relations K A m ∧ relMass A c = r)
def Full (p : ℕ) (X : SSet.{u}) (d B : ℕ) {r : ℕ} (t : Fin r → ℕ) :=
  (∀ a, 0 < t a) ∧
  ∃ (i : Parts p B t →ₗ[ℤ] Cohomology ℤ X d) (j : Cohomology ℤ X d →ₗ[ℤ] Parts p B t),
    Function.LeftInverse j i ∧
    (∀ x, j x = 0 → ∃ w, (p:ℤ) • w = x) ∧ (∀ x, j x = 0 → (p:ℤ) • x = 0 → x = 0)
def Complete (p : ℕ) (X : SSet.{u}) (m : ℕ) (B r : ℕ → ℕ) (t : ∀ i, Fin (r i) → ℕ) :=
  ∀ d ≤ m+1, Full p X d (B d) (t d)
def fieldSum (p : ℕ) [Fact p.Prime] (X : SSet.{u}) (m ε : ℕ) :=
  ∑ i ∈ degrees m ε, Module.finrank (ZMod p) (Cohomology (ZMod p) X i)
def largest (B : ℕ → ℕ) (m : ℕ) := max (freeCount B m 0) (freeCount B m 1)
def torsionCount (r : ℕ → ℕ) (m : ℕ) := ∑ d ∈ range (m+1), r d
end CapVolume.Profile
end
@[expose] public noncomputable section
namespace CapVolume.Front
open Profile Module
open scoped Simplicial Classical
universe u
variable {X : SSet.{u}} {m : ℕ}
abbrev Tor (X : SSet.{u}) (d : ℕ) :=
  {x : Cohomology ℤ X d // ∃ r : ℤ, r ≠ 0 ∧ r • x = 0}
abbrev rational (z : Chains ℤ X m) := change (Int.castRingHom ℚ) z
def suffix (X : SSet.{u}) (m d : ℕ) :=
  ∑ e ∈ (degrees m (d%2)).filter (d ≤ ·), finrank ℚ (Cohomology ℚ X e)
end CapVolume.Front
end
@[expose] public noncomputable section
namespace CapVolume.Degree
open Profile
open scoped Simplicial Classical
universe u v
variable {X : SSet.{u}} {m : ℕ} {R : Type v} [CommRing R]
abbrev castTo (R : Type v) [CommRing R] (z : Chains ℤ X m) :=
  change (Int.castRingHom R) z
def Generates (c : Chains R X m) :=
  ∀ y : Chains R X m, RelativeCycle ⊥ y → ∃ t : R, y - t • c ∈ relations R ⊥ m
/-- The integral top homology group is freely generated by the class of z. -/
def Generator (z : Chains ℤ X m) :=
  RelativeCycle ⊥ z ∧ Generates z ∧ ∀ t : ℤ, t • z ∈ relations ℤ ⊥ m → t = 0
/-- No p-torsion in homology one degree lower. -/
def Unramified (p : ℕ) (X : SSet.{u}) (d : ℕ) :=
  ∀ c : Chains ℤ X d, RelativeCycle ⊥ c → (p:ℤ) • c ∈ relations ℤ ⊥ d →
    c ∈ relations ℤ ⊥ d
abbrev bd (R : Type v) [CommRing R] {X : SSet.{u}} {m : ℕ} :
    Chains R X (m+1) →ₗ[R] Chains R X m :=
  Finsupp.linearCombination R (boundary R)
def Represents (z : Chains ℤ X m) (c : Chains R X m) :=
  RelativeCycle ⊥ c ∧ c - castTo R z ∈ relations R ⊥ m
def supportVolume (R : Type v) [CommRing R] (z : Chains ℤ X m) :=
  sInf (Set.ofPred fun n : ℕ => ∃ c : Chains R X m, Represents z c ∧ c.support.card = n)
def Multiple (z y : Chains ℤ X m) (a : ℤ) :=
  RelativeCycle ⊥ y ∧ y - a • z ∈ relations ℤ ⊥ m
def Agreement (p : ℕ) [Fact p.Prime] (z : Chains ℤ X m) :=
  supportVolume (ZMod p) z = supportVolume ℚ z ∧
  basedMass ⊥ (castTo ℤ_[p] z) = (supportVolume ℚ z:ℝ) ∧
  basedMass ⊥ (castTo ℚ_[p] z) = (supportVolume ℚ z:ℝ)
def Precision (p : ℕ) (z : Chains ℤ X m) :=
  ∀ k : ℕ, 0 < k → Detects ⊥ (castTo (Mod p k) z)
def NoSingle (p : ℕ) (z : Chains ℤ X m) :=
  ∀ (i : X _⦋m⦌) (a : Profile.Mod p 2), IsUnit a →
    Finsupp.single i a - (p:Profile.Mod p 2) • castTo (Profile.Mod p 2) z ∉
      relations (Profile.Mod p 2) ⊥ m
def twoTerm (p : ℕ) (i j : X _⦋m⦌) : Chains ℤ X m :=
  Finsupp.single i 1 + Finsupp.single j (p:ℤ)
def minimumTerms (n : ℕ) := if 0 < n ∧ n % 2 = 0 then 2 else 1
def specialCase (n p k : ℕ) := p = 2 ∧ k = 1 ∧ (n = 5 ∨ n = 7 ∨ n = 9)
def prescribedCost (n p k : ℕ) :=
  if specialCase n p k then 3 else minimumTerms n * p^k
/-- Input data at one exceptional prime. Only the displayed split part of integral
cohomology needs to be recorded. -/
def LocalData (z : Chains ℤ X m) (p k : ℕ) (R : ℝ) :=
  0 < k ∧ Precision p z ∧
  (∃ (B r : ℕ → ℕ) (t : ∀ i, Fin (r i) → ℕ) (ε : ℕ), Reading p X m B r t ∧
    max 1 R * prescribedCost m p k ≤ (freeCount B m ε : ℝ) +
      deepCount (exponents r t m ε) (k-1)) ∧
  (if specialCase m p k then
    NoSingle p z ∧ ∃ (i j : X _⦋m⦌) (a : ℤ),
      ¬(p:ℤ) ∣ a ∧ Multiple z (twoTerm p i j) ((p:ℤ)*a)
  else
    ∃ (y : Chains ℤ X m) (a : ℤ),
      ¬(p:ℤ) ∣ a ∧ Multiple z y ((p:ℤ)^k*a) ∧ y.support.card ≤ minimumTerms m)
/-- A single cycle suffices to control all the other primes. -/
def Away (z : Chains ℤ X m) (S : Finset ℕ) :=
  ∃ (y : Chains ℤ X m) (a : ℤ), Multiple z y a ∧ y.support.card ≤ minimumTerms m ∧
    a ≠ 0 ∧ ∀ q : ℕ, q.Prime → q ∉ S → ¬(q:ℤ) ∣ a
end CapVolume.Degree
end
@[expose] public noncomputable section
namespace CapVolume.Stable
open Degree Profile Spectrum Finset
open scoped Simplicial Classical
universe u v
variable {X : SSet.{u}} {m : ℕ} {I : Type*} [Fintype I] {ι : Type*}
abbrev mass (y : Chains ℤ X m) := relMass ⊥ y
/-- A family of integral top classes with positive covering degrees.
The parameter m records the dimension minus one. -/
structure Family (ι : Type*) (m : ℕ) where
  space : ι → SSet.{u}
  cycle : (i : ι) → Chains ℤ (space i) (m+1)
  degree : ι → ℕ
  positive : ∀ i, 0 < degree i
  generator : ∀ i, Generator (cycle i)
def normalized (d : ι → ℕ) (f : ι → ℝ) :=
  sInf (Set.range fun i => f i / d i)
def Family.weight (F : Family ι m) (R : Type v) [CommRing R] :=
  normalized F.degree fun i => (supportVolume R (F.cycle i):ℝ)
def Family.volume (F : Family ι m) (K : Type v) [NormedCommRing K] :=
  normalized F.degree fun i => basedMass ⊥ (castTo K (F.cycle i))
def Family.Unbounded (F : Family ι m) := ∀ n : ℕ, ∃ i, n < F.degree i
def Family.Fixed (F : Family ι m) (a : ℤ) (C : ℝ) :=
  ∀ i, ∃ y, Multiple (F.cycle i) y a ∧ mass y ≤ C
def Family.Rank (F : Family ι m) (p : ℕ) [Fact p.Prime] (b : ℝ) :=
  ∀ i, Detects ⊥ (castTo (ZMod p) (F.cycle i)) ∧
    ∃ d ≤ m+1, b * F.degree i ≤ Module.finrank (ZMod p) (Cohomology (ZMod p) (F.space i) d)
/-- Retain the factors where p divides the fixed degree. -/
def retain (D : I → ℕ) (p : ℕ) : Finset I := univ.filter (fun i => p ∣ D i)
def omitDegree (D : I → ℕ) (p : ℕ) := ∏ i ∈ (retain D p)ᶜ, D i
def scale (d : I → ℕ) := ∏ i, (d i + 1)
def growth (D d : I → ℕ) (p : ℕ) := ∏ i ∈ retain D p, (d i + 1)
def Common (D : I → ℕ) := ∃ p : ℕ, p.Prime ∧ ∀ i, p ∣ D i
def ProductDegrees (F : Family ι m) (P : (I → ℕ) → ι) :=
  ∀ d, F.degree (P d) = scale d
def ProductRank (F : Family ι m) (P : (I → ℕ) → ι) (D : I → ℕ) :=
  ∀ (d : I → ℕ) (p : ℕ), ∀ [Fact p.Prime],
    Detects ⊥ (castTo (ZMod p) (F.cycle (P d))) ∧
    ∃ j ≤ m+1, growth D d p ≤ Module.finrank (ZMod p)
      (Cohomology (ZMod p) (F.space (P d)) j)
def ProductCycles (F : Family ι m) (P : (I → ℕ) → ι) (D : I → ℕ) (C : ℝ) :=
  ∀ (d : I → ℕ) (p : Nat.Primes), ∃ y,
    Multiple (F.cycle (P d)) y (omitDegree D p : ℤ) ∧ mass y ≤ C * growth D d p
def Transfer (F : Family ι m) (P : (I → ℕ) → ι) :=
  ∀ i, ∃ d k, F.degree (P d) = k * F.degree i ∧
    ∀ x, Degree.Represents (F.cycle i) x →
      ∃ y, Degree.Represents (F.cycle (P d)) y ∧ mass y ≤ (k:ℝ) * mass x
end CapVolume.Stable
end
@[expose] public noncomputable section
namespace CapVolume.External
open Degree Profile Spectrum Stable CategoryTheory ConcreteCategory
open Finset Matrix
open scoped Simplicial Classical
universe u v
variable {X : SSet.{u}} {m n d e q k p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
  {Y : SSet.{u}} {Z : SSet.{v}}
def pair (X Y : SSet.{u}) : SSet.{u} where
  obj t := X.obj t × Y.obj t
  map f := ↾fun a => (X.map f a.1,Y.map f a.2)
  map_id := by intros;ext x <;> simp
  map_comp := by intros;ext x <;> simp
def standard (m : ℕ) : SSet.{0} where
  obj t := t.unop ⟶ ⦋m⦌
  map f := ↾fun a => f.unop ≫ a
  map_id := by intros;ext x; simp
  map_comp := by intros;ext x; simp
abbrev grid (m n : ℕ) := pair (standard m) (standard n)
abbrev unit (x : X _⦋m⦌) : Chains ℤ X m := Finsupp.single x 1
abbrev extend (f : X _⦋m⦌ → Chains ℤ Z n) := Finsupp.linearCombination ℤ f
def push (f : X _⦋m⦌ → Z _⦋n⦌) : Chains ℤ X m →ₗ[ℤ] Chains ℤ Z n :=
  extend fun x => unit (f x)
def diff (X : SSet.{u}) : (d : ℕ) → Chains ℤ X d →ₗ[ℤ] Chains ℤ X (d-1) := fun d => match d with
  | 0 => 0
  | _d+1 => bd ℤ
def start (a : ⦋d⦌ ⟶ ⦋m⦌) : ⦋d+1⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.mkHom {
    toFun := Fin.cases 0 a.toOrderHom
    monotone' := by
      intro i j h
      cases i using Fin.cases with
      | zero => simp
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (not_le_of_gt (Fin.succ_pos _) h).elim
        | succ j =>
          simpa using a.toOrderHom.monotone (Fin.succ_le_succ_iff.mp h)
  }
def initial (m n : ℕ) : (grid m n) _⦋0⦌ := (⦋0⦌.const ⦋m⦌ 0, ⦋0⦌.const ⦋n⦌ 0)
def cone (x : (grid m n) _⦋d⦌) : (grid m n) _⦋d+1⦌ := (start x.1,start x.2)
def fill : Chains ℤ (grid m n) d →ₗ[ℤ] Chains ℤ (grid m n) (d+1) := push cone
def act (x : X _⦋m⦌) (a : (standard m) _⦋d⦌) : X _⦋d⦌ :=
  X.map (show ⦋d⦌ ⟶ ⦋m⦌ from a).op x
def tile (x : X _⦋m⦌) (y : Y _⦋n⦌) (w : (grid m n) _⦋d⦌) : (pair X Y) _⦋d⦌ :=
  (act x w.1,act y w.2)
def apex (m : ℕ) : (standard m) _⦋m⦌ := 𝟙 ⦋m⦌
abbrev Rule (d : ℕ) := ∀ m n, Chains ℤ (grid m n) d
def applyRule (J : Rule d) : Chains ℤ X m →ₗ[ℤ] Chains ℤ Y n →ₗ[ℤ] Chains ℤ (pair X Y) d :=
  Finsupp.linearCombination ℤ fun x => Finsupp.linearCombination ℤ fun y => push (tile x y) (J m n)
def edge (J : Rule d) (u : Chains ℤ X m) (v : Chains ℤ Y n) :=
  applyRule J (diff _ _ u) v + (-1:ℤ)^m • applyRule J u (diff _ _ v)
def modelEdge (J : Rule d) : Rule d :=
  fun m n => edge J (unit (apex m)) (unit (apex n))
def rules : (d : ℕ) → Rule d := fun d => match d with
  | 0 => fun m n => unit (initial m n)
  | k+1 => fun m n => fill (modelEdge (rules k) m n)
def cross (d : ℕ) : Chains ℤ X m →ₗ[ℤ] Chains ℤ Y n →ₗ[ℤ] Chains ℤ (pair X Y) d :=
  applyRule (rules d)
def project (f : X ⟶ Y) : Chains ℤ X m →ₗ[ℤ] Chains ℤ Y m :=
  push (fun x => f.app _ x)
structure Sheets (k : ℕ) (y : Chains ℤ Y m) (z : Chains ℤ X m) where
  projection : X ⟶ Y
  degree : Multiple y (project projection z) (k:ℤ)
  lift : ∀ {d : ℕ}, Y _⦋d⦌ → Fin k → X _⦋d⦌
  projects : ∀ {d : ℕ} (a : Y _⦋d⦌) i, projection.app _ (lift a i) = a
  reindex : ∀ {d : ℕ} (a : Y _⦋d+1⦌) j, ∃ e : Equiv.Perm (Fin k),
    ∀ i, face j (lift a i) = lift (face j a) (e i)
def FixedSource {ι : Type*} {V : ι → SSet.{u}} (z : ∀ i, Chains ℤ (V i) m) (a : ℤ) :=
  ∃ (U : SSet.{u}) (c : Chains ℤ U m), RelativeCycle ⊥ c ∧
    ∀ i, ∃ f : U ⟶ V i, Multiple (z i) (project f c) a
def SheetsOf {ι : Type*} {V : ι → SSet.{u}} (z : ∀ i, Chains ℤ (V i) m) (d : ι → ℕ) :=
  ∃ (U : SSet.{u}) (c : Chains ℤ U m), Generator c ∧
    ∀ i, Nonempty (Sheets (d i) c (z i))
def Refinement {ι : Type*} (F : Family.{u} ι m) (P : (I → ℕ) → ι) :=
  ∀ i, ∃ d k, F.degree (P d) = k * F.degree i ∧
    Nonempty (Sheets k (F.cycle i) (F.cycle (P d)))
/-- A factor supplies maps of fixed degree, compatible lifts of simplices
and mod-p homology growth at retained primes. -/
def Factor (D : I → ℕ) (i : I) {X : (I → ℕ) → SSet.{u} }
    (z : ∀ d, Chains ℤ (X d) m) :=
  (∀ d, Generator (z d)) ∧ SheetsOf z (fun d => d i + 1) ∧ FixedSource z (D i:ℤ) ∧
  ∀ (d : I → ℕ) (p : ℕ), ∀ [Fact p.Prime], p ∣ D i →
    ∃ j ≤ m, d i + 1 ≤ Module.finrank (ZMod p) (homology (ZMod p) (⊥ : (X d).Subcomplex) j)
/-- The indicated family of classes is formed by iterated external products
of disjoint factors in any order and parenthesization. -/
inductive Assembly (D : I → ℕ) : ∀ {m : ℕ} {X : (I → ℕ) → SSet.{u} },
    (∀ d, Chains ℤ (X d) m) → Finset I → Prop where
| leaf : ∀ {m : ℕ} {X : (I → ℕ) → SSet.{u} } {z : ∀ d, Chains ℤ (X d) m}
      (i : I) (_h : Factor D i z), Assembly D z (singleton i)
| node : ∀ {m n : ℕ} {X Y : (I → ℕ) → SSet.{u} }
      {z : ∀ d, Chains ℤ (X d) m} {w : ∀ d, Chains ℤ (Y d) n} {S T : Finset I}
      (_e : Disjoint S T) (_l : Assembly D z S) (_r : Assembly D w T),
      Assembly D (X:=fun d => pair (X d) (Y d)) (fun d => cross (m+n) (z d) (w d)) (S ∪ T)
variable {ι : Type*} {F : Family.{u} ι m} {P : (I → ℕ) → ι} {D : I → ℕ}
def Structured (F : Family.{u} ι m) (P : (I → ℕ) → ι) (D : I → ℕ) :=
  (∃ (V : (I → ℕ) → SSet.{u}) (z : ∀ d, Chains ℤ (V d) (m+1)),
    Assembly D z univ ∧ ∀ d, ∃ e : V d ≅ F.space (P d),
      Degree.Represents (F.cycle (P d)) (project e.hom (z d))) ∧
  ∀ (d : I → ℕ) (p : ℕ), ∀ [Fact p.Prime],
    Detects ⊥ (castTo (ZMod p) (F.cycle (P d)))
abbrev singular (U : TopCat.{u}) := TopCat.toSSet.obj U
end CapVolume.External
end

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


universe u v

open CapVolume CapVolume.Spectrum Finset
open scoped Simplicial Classical

/-- Lemma 5.1 for simplicial pairs, allowing modules of infinite length. -/
theorem cap_length {X : SSet.{u}} {m : ℕ} {R : Type v} [CommRing R]
    (A : X.Subcomplex) (α : homology R A m) (c : Chains R X m)
    (hc : RelativeCycle A c) (hα : (relations R A m).mkQ c = α.val) (ε : ℕ) :
    ∑ d ∈ degrees m ε, Module.length R (capImage A α d) ≤
      ∑ j : c.support, Module.length R (R ∙ c j) := by
  sorry

/-- Every rectangular p-adic matrix admits a diagonal presentation.
Its sum of norms is independent of all choices. -/
theorem spectral_mass {p : ℕ} [Fact p.Prime] {I J : Type*} [Fintype I] [Fintype J]
    (D : Matrix I J ℚ_[p]) : ∃! r, Mass D r := by
  sorry

section
variable {X : SSet.{u}} {m p : ℕ} [Fact p.Prime] {A : X.Subcomplex}
  {B : Type*} [Fintype B] {U V : B → Type*} [∀ b, Fintype (U b)] [∀ b, Fintype (V b)]

/-- Proposition 5.2, rectangular cup matrices and relative p-adic classes. -/
theorem spectral_lower (α : homology ℚ_[p] A m)
    (d : B → ℕ) (u : Function.Injective d) (v : ∀ i, d i ≤ m) (w : ∀ i j, d i % 2 = d j % 2)
    (a : ∀ i, U i → Test p X (d i)) (b : ∀ i, V i → RelTest p A (m-d i))
    (r : B → ℝ) (h : ∀ i, Mass (cupMatrix α (a i) (b i)) (r i)) :
    ∑ i, r i ≤ classVolume A α := by
  sorry

/-- Proposition 5.2, determinant form for square nonsingular blocks. -/
theorem determinant_lower [∀ i, DecidableEq (U i)] (α : homology ℚ_[p] A m)
    (d : B → ℕ) (u : Function.Injective d) (v : ∀ i, d i ≤ m) (w : ∀ i j, d i % 2 = d j % 2)
    (a : ∀ i, U i → Test p X (d i)) (b : ∀ i, U i → RelTest p A (m-d i))
    (h : ∀ i, (cupMatrix α (a i) (b i)).det ≠ 0)
    (n : ℕ) (hn : 0 < n) (hn' : n = ∑ i, Fintype.card (U i)) :
    n * (∏ i, ‖(cupMatrix α (a i) (b i)).det‖) ^ (n:ℝ)⁻¹ ≤ classVolume A α := by
  sorry

end

open CapVolume.Profile

section
variable {X : SSet.{u}} {m p h : ℕ} [Fact p.Prime] {A : X.Subcomplex}
    {B r : ℕ → ℕ} {t : ∀ i, Fin (r i) → ℕ} {z : Chains ℤ_[p] X m}
    {c : Chains ℚ_[p] X m} {a : c.support → ℤ}

/-- The finite-precision torsion profile follows from integral split summands and cap injectivity. -/
theorem torsion_profile (u : Oriented A z) (v : Reading p X m B r t) (ε : ℕ)
    (w : Represents A z c) (q : Costs p c a) (g : ∀ i, a i ≤ h) :
    ProfileIneq a (freeCount B m ε) (exponents r t m ε) h := by
  sorry

/-- All finitely supported p-adic chains admit the required integral exponents. -/
theorem coefficient_exponents (c : Chains ℚ_[p] X m) :
    ∃ (a : c.support → ℤ) (h : ℕ), Costs p c a ∧ Highest a h := by
  sorry

/-- Theorem 5.3 with explicit Poincaré–Lefschetz and integral cohomology hypotheses. -/
theorem denominator_bounds (u : Oriented A z) (v : Reading p X m B r t) (ε : ℕ)
    (w : Represents A z c) (e : Reduced A c) (q : Costs p c a) (g : Highest a h) :
    Three p (freeCount B m ε) (multiplicity A m) h (exponents r t m ε) (relMass A c) := by
  sorry

/-- Comparison with the integral p-adic volume following Theorem 5.3. -/
theorem volume_interval (u : Oriented A z) (v : Reading p X m B r t) (ε : ℕ) :
    min (basedMass A z) ((freeCount B m ε:ℝ) + multiplicity A m * ((p:ℝ)-2+(p:ℝ)⁻¹)) ≤
      basedMass A (change (embed p) z) ∧ basedMass A (change (embed p) z) ≤ basedMass A z := by
  sorry

/-- Corollary 5.4, the lower estimate from sufficiently deep cyclic summands. -/
theorem deep_torsion (u : Oriented A z) (v : Reading p X m B r t) (ε : ℕ)
    (g : ∀ i, 0 < exponents r t m ε i ∧
      freeCount B m ε + Fintype.card (Factors r m ε) ≤ p^(exponents r t m ε i)) :
    (freeCount B m ε:ℝ) + Fintype.card (Factors r m ε) ≤ basedMass A (change (embed p) z) := by
  sorry

end

section
variable {X : SSet.{u}} {m p : ℕ} [Fact p.Prime] {A : X.Subcomplex}
    {B r : ℕ → ℕ} {t : ∀ i, Fin (r i) → ℕ} {z : Chains ℤ_[p] X m}

/-- Integral data determine each residual Betti number. -/
theorem residual_betti (v : Complete p X m B r t) (d : ℕ) (g : d ≤ m) :
    Module.finrank (ZMod p) (Cohomology (ZMod p) X d) = B d + r d + r (d+1) := by
  sorry

/-- Corollary 5.4 with the exact residual Betti sum and the deep-torsion criterion. -/
theorem residual_volume (u : Oriented A z) (v : Complete p X m B r t) (a : r 0 = 0)
    (b : r (m+1) = 0) (g : ∀ d ≤ m, ∀ i, largest B m + torsionCount r m ≤ p^(t d i)) :
    max (fieldSum p X m 0) (fieldSum p X m 1) = largest B m + torsionCount r m ∧
    (↑(max (fieldSum p X m 0) (fieldSum p X m 1)):ℝ) ≤ basedMass A (change (embed p) z) := by
  sorry

end

section
open CapVolume.Front CapVolume.Profile
variable {X : SSet.{u}} {m d : ℕ} {A : X.Subcomplex} {z : Chains ℤ X m}

/-- Proposition 4.1. The cardinality bound needs only integral detection. -/
theorem torsion_order (hz : RelativeCycle A z) (u : Detects A z) (p : d+1 ≤ m) :
    Finite (Tor X (d+1)) ∧ Nat.card (Tor X (d+1)) ≤ slots (d+1)^z.support.card := by
  sorry

/-- Proposition 4.1. The Betti sum and the logarithmic torsion term use the same support. -/
theorem torsion_support (hz : RelativeCycle A z) (u : Detects A z) (v : Detects A (rational z))
    (p : d+1 ≤ m) (a : 1 < slots (d+1)) :
    (suffix X m (d+1) : ℝ) + Real.logb (slots (d+1)) (Nat.card (Tor X (d+1))) ≤
      z.support.card := by
  sorry

end


section
open CapVolume.Degree CapVolume.Profile
variable {X : SSet.{u}} {m p k : ℕ} [Fact p.Prime] {z : Chains ℤ X (m+1)}

/-- Proposition 6.1 for fundamental classes with the orientation given only over the integers. -/
theorem class_thresholds (dim : 2 ≤ m+1) (g : Generator z) :
    let V := supportVolume ℚ z
    let N := supportVolume (ZMod p) z
    (threshold (m+1) (V-1) < (p:ℤ) →
      V ≤ N ∧ (V:ℝ) ≤ basedMass ⊥ (castTo ℤ_[p] z) ∧ (V:ℝ) ≤ basedMass ⊥ (castTo ℚ_[p] z)) ∧
    (threshold (m+1) N < (p:ℤ) →
      V ≤ N ∧ basedMass ⊥ (castTo ℤ_[p] z) = (N:ℝ) ∧ basedMass ⊥ (castTo ℚ_[p] z) = (N:ℝ) ∧
      (∃ c : Chains ℤ_[p] X (m+1), Represents z c ∧ relMass ⊥ c = N) ∧
      (∃ c : Chains ℚ_[p] X (m+1), Represents z c ∧ relMass ⊥ c = N)) := by
  sorry

/-- The precision gap in the same homology classes. -/
theorem class_gap (dim : 2 ≤ m+1) (g : Generator z)
    (t : threshold (m+1) (supportVolume (ZMod p) z) < (p:ℤ)^(k+1)) :
    let N := supportVolume (ZMod p) z
    let a := (N:ℝ)+(p:ℝ)^(-(k:ℤ))
    (∃ c : Chains ℤ_[p] X (m+1), Represents z c ∧ c.support.card = N) ∨
    (a ≤ basedMass ⊥ (castTo ℤ_[p] z) ∧
      (a ≤ p → a ≤ basedMass ⊥ (castTo ℚ_[p] z))) := by
  sorry

/-- The extra integral hypothesis needed for a two-way degree test modulo p. -/
theorem top_generators (g : Generator z) (u : Unramified p X m) :
    Generates (castTo (ZMod p) z) ∧ Generates (castTo ℚ z) ∧
    Generates (castTo ℤ_[p] z) ∧ Generates (castTo ℚ_[p] z) := by
  sorry

/-- Rational minimal support can be realized by an integral multiple of nonzero degree. -/
theorem nonzero_degree (g : Generator z) :
    ∃ (y : Chains ℤ X (m+1)) (a : ℤ),
      a ≠ 0 ∧ Multiple z y a ∧ y.support.card = supportVolume ℚ z := by
  sorry

/-- Only primes up to the rational threshold and divisors of one degree need checking. -/
theorem large_prime_agreement (dim : 2 ≤ m+1) (g : Generator z)
    {y : Chains ℤ X (m+1)} {a : ℤ} (h : Multiple z y a)
    (s : y.support.card = supportVolume ℚ z) (u : ¬(p:ℤ) ∣ a)
    (v : threshold (m+1) (supportVolume ℚ z - 1) < (p:ℤ)) : Agreement p z := by
  sorry

/-- The four volumes agree at all sufficiently large primes. -/
theorem eventual_agreement (dim : 2 ≤ m+1) (g : Generator z) :
    ∃ b : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], b < p → Agreement p z := by
  sorry

end


section
open CapVolume.Degree CapVolume.Profile
variable {X : SSet.{u}} {m p k : ℕ} [Fact p.Prime] {z : Chains ℤ X (m+1)}

/-- Section 7. A degree-one class costs at least the parity floor. -/
theorem parity_floor (g : Generator z) :
    minimumTerms (m+1) ≤ supportVolume ℚ z ∧
    minimumTerms (m+1) ≤ supportVolume (ZMod p) z ∧
    (supportVolume (ZMod p) z:ℝ) ≤ basedMass ⊥ (castTo ℤ_[p] z) ∧
    (↑(min (supportVolume (ZMod p) z) p):ℝ) ≤ basedMass ⊥ (castTo ℚ_[p] z) := by
  sorry

/-- Appendix. The obstruction modulo p² and the two-term cycle force cost p+1. -/
theorem two_term_volume {a : ℤ} {i j : X _⦋m+1⦌} (g : Generator z)
    (v : Precision p z) (u : NoSingle p z) (h : p+1 ≤ supportVolume (ZMod p) z)
    (d : Multiple z (twoTerm p i j) ((p:ℤ)*a)) (e : ¬(p:ℤ) ∣ a) :
    basedMass ⊥ (castTo ℚ_[p] z) = (p:ℝ)+1 := by
  sorry

/-- Section 7. All volume conclusions from the geometric and cohomological input cycles. -/
theorem prescribed_volumes (g : Generator z) (S : Finset ℕ) (k : ℕ → ℕ) (R : ℕ → ℝ)
    (u : Away z S) (v : ∀ p ∈ S, LocalData z p (k p) (R p)) :
    supportVolume ℚ z = minimumTerms (m+1) ∧
    ∀ p : ℕ, ∀ [Fact p.Prime],
      (p ∈ S →
        basedMass ⊥ (castTo ℚ_[p] z) = prescribedCost (m+1) p (k p) ∧
        (supportVolume (ZMod p) z:ℝ) ≤ basedMass ⊥ (castTo ℤ_[p] z) ∧
        R p * prescribedCost (m+1) p (k p) ≤ (supportVolume (ZMod p) z:ℝ)) ∧
      (p ∉ S → Agreement p z) := by
  sorry

end


section
open CapVolume.Stable CapVolume.Profile
variable {ι I : Type*} [Fintype I] {m p : ℕ} [Fact p.Prime] {a : ℤ} {b C : ℝ}
  {F : Family ι m} {P : (I → ℕ) → ι} {D : I → ℕ}

/-- Section 3. A fixed nonzero degree and bounded integral costs imply vanishing. -/
theorem stable_vanishing (v : F.Unbounded) (u : a ≠ 0) (t : F.Fixed a C) :
    F.weight ℚ = 0 ∧ F.volume ℚ_[p] = 0 ∧
    (¬(p:ℤ) ∣ a → F.weight (ZMod p) = 0 ∧ F.volume ℤ_[p] = 0) := by
  sorry

/-- Section 3. Linear rank growth gives both lower bounds at a retained prime. -/
theorem stable_lower [Nonempty ι] (g : F.Rank p b) :
    b ≤ F.weight (ZMod p) ∧ F.weight (ZMod p) ≤ F.volume ℤ_[p] := by
  sorry

/-- Proposition 3.2 from mod-p product ranks and cycles of omitted degrees. -/
theorem product_growth (v : ProductRank F P D) (c : 0 ≤ C) (u : ProductCycles F P D C) :
    ∃ K : ℝ, 0 < K ∧ ∀ d : I → ℕ, ∃ p : Nat.Primes,
      (∀ q : Nat.Primes, growth D d q ≤ growth D d p) ∧
      (growth D d p:ℝ) ≤ basedMass ⊥ (F.cycle (P d)) ∧
      basedMass ⊥ (F.cycle (P d)) ≤ K * growth D d p := by
  sorry

/-- Section 3. Under transfer, a common prime is necessary and sufficient. -/
theorem stable_product (g : ProductDegrees F P) (v : ProductRank F P D)
    (c : 0 ≤ C) (u : ProductCycles F P D C) (t : Transfer F P) :
    0 < F.volume ℤ ↔ Common D := by
  sorry

end


section
open CapVolume.Stable CapVolume.Profile CapVolume.External CapVolume.Degree
variable {ι I : Type*} [Fintype I] {m : ℕ} {F : Family.{u} ι m}
  {P : (I → ℕ) → ι} {D : I → ℕ}

/-- Proposition 3.2 and the stable criterion for actual products assembled from the individual factors. -/
theorem assembled_products (g : Structured F P D) :
    (∃ K : ℝ, 0 < K ∧ ∀ d : I → ℕ, ∃ p : Nat.Primes,
      (∀ q : Nat.Primes, growth D d q ≤ growth D d p) ∧
      (growth D d p:ℝ) ≤ basedMass ⊥ (F.cycle (P d)) ∧
      basedMass ⊥ (F.cycle (P d)) ≤ K * growth D d p) ∧
    (ProductDegrees F P → Refinement F P → (0 < F.volume ℤ ↔ Common D)) := by
  sorry

/-- The arithmetic of a tower from fixed-degree maps and linear growth of homology ranks. -/
theorem stable_sources {a : ℤ} (S : Finset ℕ) (R : ℕ → ℝ)
    (v : F.Unbounded) (u : a ≠ 0) (t : FixedSource F.cycle a)
    (h : ∀ p : ℕ, p.Prime → p ∉ S → ¬(p:ℤ) ∣ a)
    (g : ∀ p : ℕ, ∀ [Fact p.Prime], p ∈ S → ∀ i,
      Detects ⊥ (castTo (ZMod p) (F.cycle i)) ∧
      ∃ d ≤ m+1, R p * F.degree i ≤ Module.finrank (ZMod p)
        (homology (ZMod p) (⊥ : (F.space i).Subcomplex) d)) :
    ∀ p : ℕ, ∀ [Fact p.Prime],
      F.weight ℚ = 0 ∧ F.volume ℚ_[p] = 0 ∧
      (p ∉ S → F.weight (ZMod p) = 0 ∧ F.volume ℤ_[p] = 0) ∧
      (p ∈ S → R p ≤ F.weight (ZMod p) ∧ F.weight (ZMod p) ≤ F.volume ℤ_[p]) := by
  sorry

end

section
open CategoryTheory CapVolume.External CapVolume.Degree CapVolume.Stable
variable {m k : ℕ} {U V : TopCat.{u}} {f : U ⟶ V}

/-- Transfer of integral representatives along a finite topological covering. -/
theorem cover_transfer (h : IsCoveringMap f) (l : 0 < k)
    (v : ∀ b : V, Nat.card {u : U // f u = b} = k)
    {y : Chains ℤ (singular V) m} {z : Chains ℤ (singular U) m}
    (g : Generator z) (u : Generator y)
    (a : Multiple y (project (TopCat.toSSet.map f) z) (k:ℤ))
    {x : Chains ℤ (singular V) m} (t : Degree.Represents y x) :
    ∃ c, Degree.Represents z c ∧ mass c ≤ (k:ℝ) * mass x ∧
      project (TopCat.toSSet.map f) c = (k:ℤ) • x := by
  sorry

end

end BoundaryMinors
