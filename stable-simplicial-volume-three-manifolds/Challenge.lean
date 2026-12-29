module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section

namespace JSJLocal

open MeasureTheory Set Filter
open scoped ENNReal

variable {R I P V Y : Type*} [CommRing R] {N : RingSeminorm R}

variable [AddCommGroup V] [Module ℝ V]

/-- At every cut, tetrahedron vertices on one side project to a single
point on the other. The points on the cut may be assigned to either side. -/
def Cut (x : P → Fin 4 → V) : Prop :=
  ∀ v w, v ≠ w → ∃ q r, ∀ j, x v j = q ∨ x w j = r

variable [MeasurableSpace Y] {μ : Measure Y}

/-- Local straightening data for one cycle. The measure space is the
disjoint union of the complete interiors of the hyperbolic pieces. P indexes
lifts, with only finitely many relevant lifts for each simplex. -/
structure Straight (μ : Measure Y) (v₃ : ℝ) (s : Finset I) (a : I → R)
    (x : I → P → Fin 4 → V) (pieces : I → Finset P)
    (U : I → P → Set Y) (D : I → P → Y → ℤ) : Prop where
  cut : ∀ i ∈ s, Cut (x i)
  volume : ∀ i ∈ s, ∀ v ∈ pieces i, μ (U i v) ≤ ENNReal.ofReal v₃
  degenerate : ∀ i ∈ s, ∀ v ∈ pieces i,
    ¬ AffineIndependent ℝ (x i v) → μ (U i v) = 0
  missed : ∀ i ∈ s, ∀ v ∈ pieces i, ∀ y, y ∉ U i v → D i v y = 0
  degree : ∀ᵐ y ∂μ, ∑ i ∈ s, a i * ∑ v ∈ pieces i, (D i v y : R) = 1

end JSJLocal

namespace JSJLocal
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {X R : Type*} [CommRing R]

/-- The coefficient lists of admissible fundamental cycles in a cover i.
Multiple occurrences and zeros are allowed. -/
abbrev Lists (X R : Type*) := X → (n : ℕ) → (Fin n → R) → Prop

def costs (N : R → ℝ) (F : Lists X R) (d : X → ℕ) (i : X) : Set ℝ :=
  {u | ∃ n a, F i n a ∧ u = (∑ j, N (a j)) / (d i : ℝ)}

def total (N : R → ℝ) (F : Lists X R) (d : X → ℕ) : Set ℝ :=
  ⋃ i, costs N F d i

noncomputable def intCost (m : ℤ) := |(m : ℝ)|

end JSJLocal

namespace JSJLocal
noncomputable section
open Set Metric Topology Convexity Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def depth (x : E) : ℝ := 1 - ‖x‖^2

def height (ξ x : E) : ℝ := (1 - inner ℝ ξ x)^2

/-- Sublevel of the squared horofunction together with its ideal centre. -/
def horo (ξ : E) (ε : ℝ) : Set E := {x | x = ξ ∨ height ξ x < ε * depth x}

/-- K is taken with the cusp topology. -/
structure Cusp (K : Set E) where
  val : E
  mem : val ∈ K

def generators (K : Set E) : Set (Set (Cusp K)) :=
  {S | (∃ U : Set E, IsOpen U ∧ S = Cusp.val ⁻¹' U) ∨
     (∃ ξ : E, ‖ξ‖ = 1 ∧ ∃ ε : ℝ, 0 < ε ∧ S = Cusp.val ⁻¹' horo ξ ε)}

instance cuspTopology (K : Set E) : TopologicalSpace (Cusp K) :=
  TopologicalSpace.generateFrom (generators K)

variable {K : Set E} {I : Type*} [Fintype I]

abbrev Ray (K : Set E) := Cusp K × Set.Ioi (0 : ℝ)

def vec (x : Ray K) : ℝ × E := (x.2, x.2.val • x.1.val)

def amt (f : I → Ray K) (w : StdSimplex ℝ I) (i : I) := w.weights i * (f i).2.val

omit [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem amt_nonneg (f : I → Ray K) (w : StdSimplex ℝ I) (i : I) : 0 ≤ amt f w i :=
  mul_nonneg (w.weights_nonneg i) (f i).2.property.le

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem total_pos (f : I → Ray K) (w : StdSimplex ℝ I) : 0 < ∑ i, amt f w i := by
  obtain ⟨i,hi,hu⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, w.weights i ≠ 0 by
    rw [w.total_of_fintype]; exact one_ne_zero)
  exact sum_pos' (fun i _ => amt_nonneg f w i)
    ⟨i,hi,mul_pos ((w.weights_nonneg i).lt_of_ne (Ne.symm hu)) (f i).2.property⟩

def combine (hk : Convex ℝ K) (f : I → Ray K) (w : StdSimplex ℝ I) : Ray K :=
  (⟨univ.centerMass (amt f w) (fun i => (f i).1.val),
     hk.centerMass_mem (fun i _ => amt_nonneg f w i) (total_pos f w) (fun i _ => (f i).1.mem)⟩,
   ⟨_,total_pos f w⟩)

def project (hk : Convex ℝ K) (f : StdSimplex ℝ I → Ray K) (x : StdSimplex ℝ I) :=
  combine hk (fun i => f (.single i)) x

def prism (hk : Convex ℝ K) (f : StdSimplex ℝ I → Ray K) (t : unitInterval) (x : StdSimplex ℝ I) :=
  combine hk (fun i : Fin 2 => if i = 0 then f x else project hk f x)
    (StdSimplex.equivIcc.symm t)

end
end JSJLocal

open scoped Simplicial
open CategoryTheory Finset

namespace JSJLocal

noncomputable section

universe u v w
variable {X : SSet.{u}} {m n d q : ℕ} {R : Type v} [CommRing R]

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

def δ (R : Type v) [CommRing R] {V : Type w} [AddCommGroup V] [Module R V] (a : X _⦋d⦌ → V)
    (x : X _⦋d+1⦌) : V := ∑ i ∈ range (d+2), (-1:R)^i • a (face i x)

/-- A list of simplices with coefficients is a cycle if the integral
against every coboundary vanishes. -/
def Cycle {I : Type*} (s : Finset I) (c : I → R) (x : I → X _⦋m+1⦌) : Prop :=
  ∀ a : X _⦋m⦌ → R, ∑ i ∈ s, c i * δ R a (x i) = 0

def width : ℕ → ℕ
  | 0 => 2
  | k+1 => width k + 2

/-- The pairing cochain u^k cup y cup z. -/
def form (a y : X _⦋2⦌ → R) (z : X _⦋1⦌ → R) :
    (k : ℕ) → X _⦋width k+1⦌ → R
  | 0, x => y (front 2 x) * z (back 1 x)
  | k+1, x => a (front 2 x) * form a y z k (back (width k+1) x)

end
end JSJLocal

namespace JSJLocal
open scoped Simplicial
open Monoid Equiv Set

abbrev Free (A : Type) [Group A] := Coprod A (Multiplicative ℤ)

variable {A : Type} [Group A]

abbrev shift (A : Type) [Group A] (n : ℤ) : Free A := Coprod.inr (Multiplicative.ofAdd n)

variable {X : SSet}
def red (p : ℕ) {n : ℕ} (a : X _⦋n⦌ → ℤ) := fun x => (a x : ZMod p)

def fixedCosets (H : Subgroup (Free A)) : Set (Free A ⧸ H) :=
  {z | ∀ a : A, (Coprod.inl a : Free A) • z = z}

/-- Input on a cover with r fixed sheets. A minimizing cycle may be used. -/
def PairData (p k r : ℕ) (W : ℝ) : Prop :=
  ∃ (X : SSet.{0}) (n : ℕ) (x : Fin n → X _⦋width k+1⦌) (c : Fin n → ZMod p)
    (Y : Fin r → X _⦋2⦌ → ℤ) (z : Fin r → X _⦋1⦌ → ZMod p) (a : X _⦋2⦌ → ℤ),
    (n : ℝ) ≤ W ∧ Cycle Finset.univ c x ∧
    (∀ i, ∃ t : X _⦋1⦌ → ℤ, ∀ b, δ ℤ t b = p * Y i b) ∧
    (∀ j, Closed (ZMod p) (z j)) ∧ (∃ t : X _⦋1⦌ → ℤ, ∀ b, δ ℤ t b = p * a b) ∧
    (∀ i j, i ≠ j → ∑ u, c u * form (red p a) (red p (Y i)) (z j) k (x u) = 0) ∧
    ∀ i, ∑ u, c u * form (red p a) (red p (Y i)) (z i) k (x u) ≠ 0

noncomputable def factor (p k : ℕ) : ℝ := 2^k * Real.log p / Real.log 2

noncomputable def cost (W : Subgroup (Free A) → ℝ) (H : Subgroup (Free A)) := W H / H.index

structure CoverCosts (p k : ℕ) (W : Subgroup (Free A) → ℝ) : Prop where
  nonneg : ∀ H, H.FiniteIndex → 0 ≤ W H
  transfer : ∀ H K, H.FiniteIndex → K.FiniteIndex → K ≤ H → cost W K ≤ cost W H
  handles : ∀ H, H.FiniteIndex → fixedCosets H = ∅ →
    1 + (1 - 1/(p:ℝ))*H.index ≤ W H ∧
    W H ≤ 3 * (2*(k:ℝ)+3) * (2*k+4) * (1 + (1 - 1/(p:ℝ))*H.index)
  lens : ∀ H, H.FiniteIndex → 0 < (fixedCosets H).ncard →
    PairData p k (fixedCosets H).ncard (W H)

section

open MeasureTheory Set Filter
open scoped ENNReal

variable {R I P V Y : Type*} [CommRing R] {N : RingSeminorm R}

variable [AddCommGroup V] [Module ℝ V] [MeasurableSpace Y] {μ : Measure Y}
variable {v₃ : ℝ} {s : Finset I} {a : I → R}
    {x : I → P → Fin 4 → V} {pieces : I → Finset P}
    {U : I → P → Set Y} {D : I → P → Y → ℤ}

theorem tree_bound {x : P → Fin 4 → V} (hx : Cut x) :
    Set.Subsingleton {v | AffineIndependent ℝ (x v)} := by
  sorry

theorem large_simplices (h : IsNonarchimedean N) (hn : N 1 = 1)
    (st : Straight μ v₃ s a x pieces U D) :
    μ univ ≤ ENNReal.ofReal v₃ * ↑(s.filter (fun i => 1 ≤ N (a i))).card := by
  sorry

end

section

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {X R : Type*} [CommRing R]

variable {N : RingSeminorm R} {F : Lists X R} {Z : Lists X ℤ} {d : X → ℕ}
    {v : ℝ}

theorem vanishing (h : IsNonarchimedean N) (hn : N 1 = 1)
    (hz : ∀ i n a, Z i n a → F i n (fun j => (a j : R)))
    (hi : IsGLB (total intCost Z d) 0) : IsGLB (total N F d) 0 := by
  sorry

theorem sphere_cover (h : IsNonarchimedean N) (hn : N 1 = 1)
    (hd : ∀ i, 0 < d i) (j : X) (hj : ∀ i, d i ≤ d j)
    (hs : F j 1 (fun _ => 1))
    (ho : ∀ i n a, F i n a → ∃ D : Fin n → ℤ, ∑ k, a k * (D k : R) = 1) :
    IsGLB (total N F d) (1 / (d j : ℝ)) := by
  sorry

theorem positive_volume {Y P V : Type*} [MeasurableSpace Y]
    [AddCommGroup V] [Module ℝ V]
    {μ : X → Measure Y} {v₃ : ℝ}
    (h : IsNonarchimedean N) (hn : N 1 = 1)
    (hd : ∀ i, 0 < d i) (hv : 0 < v₃)
    (hz : ∀ i n a, Z i n a → F i n (fun j => (a j : R)))
    (hi : IsGLB (total intCost Z d) v)
    (hm : ∀ i, μ i univ = ENNReal.ofReal (v₃ * (v * d i)))
    (hs : ∀ i n a, F i n a → ∃ (x : Fin n → P → Fin 4 → V), ∃ pieces U D,
      Straight (μ i) v₃ Finset.univ a x pieces U D) :
    IsGLB (total N F d) v := by
  sorry

theorem cofinal_limit {u : X → ℝ} {S : X → Set ℝ} {f : ℕ → X}
    (h : IsGLB (⋃ i, S i) v) (hi : ∀ i, IsGLB (S i) (u i))
    (hc : ∀ i, ∃ n, u (f n) ≤ u i)
    (hm : Antitone (u ∘ f)) : Tendsto (u ∘ f) atTop (𝓝 v) := by
  sorry

end

section

open Set Metric Topology Filter Convexity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {I J : Type*} [Fintype I] [Fintype J]

theorem horoball_basis (x : Cusp K) (hx : ‖x.val‖ = 1) :
    (𝓝 x).HasBasis (fun ε : ℝ => 0 < ε) (fun ε => Cusp.val ⁻¹' horo x.val ε) := by
  sorry

theorem ideal_points (h : K ⊆ closedBall (0:E) 1) :
    convexHull ℝ K ⊆ ball (0:E) 1 ∪ K := by
  sorry

theorem convex_homotopy (hK : Convex ℝ K) (hn : K.Nonempty)
    (h : K ⊆ closedBall (0:E) 1) : ContractibleSpace (Cusp K) := by
  sorry

theorem cusp_homotopy (h : K ⊆ closedBall (0:E) 1) :
    ContractibleSpace (Cusp (ball (0:E) 1 ∪ K)) := by
  sorry

theorem straightening (hk : Convex ℝ K) (hK : K ⊆ closedBall (0:E) 1)
    (f : C(StdSimplex ℝ I, Ray K)) :
    ∃ g : C(StdSimplex ℝ I, Ray K), ∃ H : ContinuousMap.Homotopy f g,
      (∀ t x, H (t,x) = prism hk f t x) ∧
      (∀ x, (g x).1.val ∈ convexHull ℝ (Set.range fun i => (f (.single i)).1.val)) ∧
      ∀ t i, H (t, .single i) = f (.single i) := by
  sorry

theorem natural_faces (hk : Convex ℝ K) (f : StdSimplex ℝ J → Ray K)
    (φ : I → J) (t : unitInterval) (x : StdSimplex ℝ I) :
    prism hk f t (x.map φ) = prism hk (f ∘ StdSimplex.map φ) t x := by
  sorry

theorem linear_transport (hk : Convex ℝ K) (f g : StdSimplex ℝ I → Ray K)
    (L : (ℝ × E) →ₗ[ℝ] (ℝ × E)) (h : ∀ x, L (vec (f x)) = vec (g x))
    (t : unitInterval) (x : StdSimplex ℝ I) :
    L (vec (prism hk f t x)) = vec (prism hk g t x) := by
  sorry

theorem relative_prism (hk : Convex ℝ K) (f : StdSimplex ℝ I → Ray K)
    {z : E} (hz : ∀ x, (f x).1.val = z) (t : unitInterval) (x : StdSimplex ℝ I) :
    (prism hk f t x).1.val = z := by
  sorry

end

section

open Monoid Filter Topology
variable {A : Type} [Group A]

theorem fixed_tower [Finite A] {θ : ℝ} (h : θ < 1) :
    ∃ H : ℕ → Subgroup (Free A), Antitone H ∧ (⨅ i, H i) = ⊥ ∧
      ∀ i, (H i).FiniteIndex ∧
        (∀ z : Free A ⧸ H i, ∃ n, (shift A n : Free A ⧸ H i) = z) ∧
        θ * (H i).index < (fixedCosets (H i)).ncard := by
  sorry

theorem cofinal_tower (A : Type) [Group A] [Finite A] :
    ∃ N : ℕ → Subgroup (Free A), Antitone N ∧ (⨅ i, N i) = ⊥ ∧
      (∀ i, (N i).FiniteIndex ∧ (N i).Normal) ∧
      (∀ H : Subgroup (Free A), H.FiniteIndex → ∃ i, N i ≤ H) := by
  sorry

theorem tower_separation (A : Type) [Group A] [Finite A] [Nontrivial A]
    {θ : ℝ} (hθ : 0 ≤ θ) (ht : θ < 1) :
    ∃ N H : ℕ → Subgroup (Free A), Antitone N ∧ (⨅ i, N i) = ⊥ ∧
      (∀ i, (N i).FiniteIndex ∧ (N i).Normal) ∧
      (∀ K : Subgroup (Free A), K.FiniteIndex → ∃ i, N i ≤ K) ∧
      Antitone H ∧ (⨅ i, H i) = ⊥ ∧ (∀ i, (H i).FiniteIndex) ∧
      ∀ p : ℕ, p.Prime → ∀ k : ℕ, ∀ W : Subgroup (Free A) → ℝ, CoverCosts p k W →
      ∃ L B : ℝ, Tendsto (cost W ∘ N) atTop (𝓝 L) ∧ Tendsto (cost W ∘ H) atTop (𝓝 B) ∧
        1 - 1/(p:ℝ) ≤ L ∧ L ≤ 3 * (2*(k:ℝ)+3) * (2*k+4) * (1 - 1/(p:ℝ)) ∧
        θ * factor p k ≤ B := by
  sorry

end

section

open scoped Simplicial
variable {X : SSet} {p r k : ℕ} [Fact p.Prime] {I : Type*}

theorem support_estimate {s : Finset I} {x : I → X _⦋width k+1⦌} {c : I → ZMod p}
    (hc : Cycle s c x) (Y : Fin r → X _⦋2⦌ → ℤ) (z : Fin r → X _⦋1⦌ → ZMod p)
    (hy : ∀ i, ∃ t : X _⦋1⦌ → ℤ, ∀ b, δ ℤ t b = p * Y i b)
    (hz : ∀ j, Closed (ZMod p) (z j)) (hr : 0 < r)
    (a : X _⦋2⦌ → ℤ) (ha : ∃ t : X _⦋1⦌ → ℤ, ∀ b, δ ℤ t b = p * a b)
    (hoff : ∀ i j, i ≠ j →
      ∑ u ∈ s, c u * form (red p a) (red p (Y i)) (z j) k (x u) = 0)
    (hon : ∀ i,
      ∑ u ∈ s, c u * form (red p a) (red p (Y i)) (z i) k (x u) ≠ 0) :
    p ^ (r * 2^k) < 2 ^ s.card := by
  sorry

end

end JSJLocal
