module

public import Proofs

@[expose] public section

namespace JSJLocal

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
  exact single_piece hx

theorem large_simplices (h : IsNonarchimedean N) (hn : N 1 = 1)
    (st : Straight μ v₃ s a x pieces U D) :
    μ univ ≤ ENNReal.ofReal v₃ * ↑(s.filter (fun i => 1 ≤ N (a i))).card := by
  exact count h hn st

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
  exact zero_volume h hn hz hi

theorem sphere_cover (h : IsNonarchimedean N) (hn : N 1 = 1)
    (hd : ∀ i, 0 < d i) (j : X) (hj : ∀ i, d i ≤ d j)
    (hs : F j 1 (fun _ => 1))
    (ho : ∀ i n a, F i n a → ∃ D : Fin n → ℤ, ∑ k, a k * (D k : R) = 1) :
    IsGLB (total N F d) (1 / (d j : ℝ)) := by
  exact spherical h hn hd j hj hs ho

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
  exact geometric h hn hd hv hz hi hm hs

theorem cofinal_limit {u : X → ℝ} {S : X → Set ℝ} {f : ℕ → X}
    (h : IsGLB (⋃ i, S i) v) (hi : ∀ i, IsGLB (S i) (u i))
    (hc : ∀ i, ∃ n, u (f n) ≤ u i)
    (hm : Antitone (u ∘ f)) : Tendsto (u ∘ f) atTop (𝓝 v) := by
  exact tower h hi hc hm

end

section

open Set Metric Topology Filter Convexity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {I J : Type*} [Fintype I] [Fintype J]

theorem horoball_basis (x : Cusp K) (hx : ‖x.val‖ = 1) :
    (𝓝 x).HasBasis (fun ε : ℝ => 0 < ε) (fun ε => Cusp.val ⁻¹' horo x.val ε) := by
  exact cusp_basis x hx

theorem ideal_points (h : K ⊆ closedBall (0:E) 1) :
    convexHull ℝ K ⊆ ball (0:E) 1 ∪ K := by
  exact ideal_hull h

theorem convex_homotopy (hK : Convex ℝ K) (hn : K.Nonempty)
    (h : K ⊆ closedBall (0:E) 1) : ContractibleSpace (Cusp K) := by
  exact cusp_contractible hK hn h

theorem cusp_homotopy (h : K ⊆ closedBall (0:E) 1) :
    ContractibleSpace (Cusp (ball (0:E) 1 ∪ K)) := by
  exact klein_contractible h

theorem straightening (hk : Convex ℝ K) (hK : K ⊆ closedBall (0:E) 1)
    (f : C(StdSimplex ℝ I, Ray K)) :
    ∃ g : C(StdSimplex ℝ I, Ray K), ∃ H : ContinuousMap.Homotopy f g,
      (∀ t x, H (t,x) = prism hk f t x) ∧
      (∀ x, (g x).1.val ∈ convexHull ℝ (Set.range fun i => (f (.single i)).1.val)) ∧
      ∀ t i, H (t, .single i) = f (.single i) := by
  exact prism_project hk hK f

theorem natural_faces (hk : Convex ℝ K) (f : StdSimplex ℝ J → Ray K)
    (φ : I → J) (t : unitInterval) (x : StdSimplex ℝ I) :
    prism hk f t (x.map φ) = prism hk (f ∘ StdSimplex.map φ) t x := by
  exact prism_face hk f φ t x

theorem linear_transport (hk : Convex ℝ K) (f g : StdSimplex ℝ I → Ray K)
    (L : (ℝ × E) →ₗ[ℝ] (ℝ × E)) (h : ∀ x, L (vec (f x)) = vec (g x))
    (t : unitInterval) (x : StdSimplex ℝ I) :
    L (vec (prism hk f t x)) = vec (prism hk g t x) := by
  exact prism_linear hk f g L h t x

theorem relative_prism (hk : Convex ℝ K) (f : StdSimplex ℝ I → Ray K)
    {z : E} (hz : ∀ x, (f x).1.val = z) (t : unitInterval) (x : StdSimplex ℝ I) :
    (prism hk f t x).1.val = z := by
  exact prism_constant hk f hz t x

end

section

open Monoid Filter Topology
variable {A : Type} [Group A]

theorem fixed_tower [Finite A] {θ : ℝ} (h : θ < 1) :
    ∃ H : ℕ → Subgroup (Free A), Antitone H ∧ (⨅ i, H i) = ⊥ ∧
      ∀ i, (H i).FiniteIndex ∧
        (∀ z : Free A ⧸ H i, ∃ n, (shift A n : Free A ⧸ H i) = z) ∧
        θ * (H i).index < (fixedCosets (H i)).ncard := by
  exact fixed_point_tower h

theorem cofinal_tower (A : Type) [Group A] [Finite A] :
    ∃ N : ℕ → Subgroup (Free A), Antitone N ∧ (⨅ i, N i) = ⊥ ∧
      (∀ i, (N i).FiniteIndex ∧ (N i).Normal) ∧
      (∀ H : Subgroup (Free A), H.FiniteIndex → ∃ i, N i ≤ H) := by
  exact normal_tower A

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
  exact gap_towers A hθ ht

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
  exact simultaneous hc Y z hy hz hr a ha hoff hon

end

end JSJLocal

namespace JSJLocal.Transport
noncomputable section
open Function Finset Filter Convexity Metric MeasureTheory
open scoped Classical ENNReal

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {n : ℕ}
variable {P : Type*} {A : Set Z} {B : Set X}
variable {I R : Type*} [CommRing R] {s : Finset I} {a : I → R} {σ : I → Sim X 3}
open Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {D : Set E}

theorem lifted_count [MeasurableSpace Z] {μ : Measure Z} {c : ℝ} {N : RingSeminorm R}
    (G : Lifts B A P D) (h : IsNonarchimedean N) (hn : N 1 = 1)
    (hc : CycleAt B s a σ)
    (hy : ∀ᵐ y ∂μ, ∃ z, Oriented G s a σ y z)
    (ht : ∀ i ∈ s, Cut (vertices G (σ i)))
    (hv : ∀ i ∈ s, ∀ v ∈ G.active (σ i), μ (hull G (σ i) v) ≤ ENNReal.ofReal c)
    (hd : ∀ i ∈ s, ∀ v ∈ G.active (σ i),
      ¬ AffineIndependent ℝ (vertices G (σ i) v) → μ (hull G (σ i) v) = 0) :
    μ Set.univ ≤ ENNReal.ofReal c * ↑(s.filter (fun i => 1 ≤ N (a i))).card := by
  exact large_count G h hn hc hy ht hv hd

end
end JSJLocal.Transport
