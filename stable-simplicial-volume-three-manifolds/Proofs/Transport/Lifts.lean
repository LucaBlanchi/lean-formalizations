module
public import Proofs.Transport.Orientation

@[expose] public noncomputable section
namespace JSJLocal.Transport
open Function Finset Filter
open scoped Classical

open Convexity
variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {n : ℕ}
variable {P : Type*} {A : Set Z} {B : Set X}
variable {I R : Type*} [CommRing R] {s : Finset I} {a : I → R} {σ : I → Sim X 3}
open Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {D : Set E}

/-- Models in homogeneous coordinates for the lifted retractions of the pieces.
No hypothesis here on straightening, homotopy or degree. -/
structure Lifts (B : Set X) (A : Set Z) (P : Type*) (D : Set E) where
  convex : Convex ℝ D
  ball : D ⊆ closedBall (0:E) 1
  proj : P → C(Cusp D, Z)
  lift : ∀ {d : ℕ}, Sim X d → P → Sim (Ray D) d
  active : ∀ {d : ℕ}, Sim X d → Finset P
  trivial : ∀ {d : ℕ} (τ : Sim X d) v, v ∉ active τ →
    ∃ c : Cusp D, proj v c ∈ A ∧ ∀ x, (lift τ v x).1 = c
  boundary : ∀ {d : ℕ} (τ : Sim X d), Set.range τ ⊆ B → active τ = ∅
  deck : ∀ {d : ℕ} (τ : Sim X (d+1)) (j : Fin (d+2)), ∃ e : P ≃ P,
    ∀ v, ∃ L : (ℝ × E) →ₗ[ℝ] (ℝ × E),
      (∀ x : Δ d, L (vec (lift τ v (x.map j.succAbove))) = vec (lift (face τ j) (e v) x)) ∧
      ∀ p q : Ray D, L (vec p) = vec q → proj v p.1 = proj (e v) q.1

variable (G : Lifts B A P D)

def original (τ : Sim X n) (v : P) : Sim Z n :=
  ⟨fun x => G.proj v (G.lift τ v x).1,
    (G.proj v).continuous.comp (G.lift τ v).continuous.fst⟩

def vertices (τ : Sim X 3) (v : P) (j : Fin 4) :=
  (G.lift τ v (.single j)).1.val

def hull (τ : Sim X 3) (v : P) : Set Z :=
  G.proj v '' (Cusp.val ⁻¹' convexHull ℝ (Set.range (vertices G τ v)))

def tracePrism (τ : Sim X n) (v : P) : Hom Z n :=
  ⟨fun u => G.proj v (prism G.convex (G.lift τ v) u.1 u.2).1,
    (G.proj v).continuous.comp
      (prism_continuous G.convex G.ball (G.lift τ v).continuous).fst⟩

end JSJLocal.Transport
