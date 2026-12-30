module
public import Proofs.Transport.Descent
public import Proofs.Count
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

open MeasureTheory
open scoped ENNReal

/-- Input on the unstraightened projections, with the local fundamental
class supplied as a relative chain equation. -/
def Oriented (G : Lifts B A P D) (s : Finset I) (a : I → R) (σ : I → Sim X 3)
    (y : Z) (z : Sim Z 3 → ℤ) : Prop :=
  y ∉ A ∧ Closed z ∧ (∀ τ : Sim Z 3, y ∉ Set.range τ → z τ = 0) ∧
  ∃ (x : X) (τ : Sim X 3) (v : P), Local s a σ x τ ∧
    (∀ η : Sim X 3, x ∉ Set.range η → ∀ w, y ∉ Set.range (original G η w)) ∧
    v ∈ G.active τ ∧ z (original G τ v) = 1 ∧
    ∀ w, w ≠ v → y ∉ Set.range (original G τ w)

theorem large_count [MeasurableSpace Z] {μ : Measure Z} {c : ℝ} {N : RingSeminorm R}
    (G : Lifts B A P D) (h : IsNonarchimedean N) (hn : N 1 = 1)
    (hc : CycleAt B s a σ)
    (hy : ∀ᵐ y ∂μ, ∃ z, Oriented G s a σ y z)
    (ht : ∀ i ∈ s, Cut (vertices G (σ i)))
    (hv : ∀ i ∈ s, ∀ v ∈ G.active (σ i), μ (hull G (σ i) v) ≤ ENNReal.ofReal c)
    (hd : ∀ i ∈ s, ∀ v ∈ G.active (σ i),
      ¬ AffineIndependent ℝ (vertices G (σ i) v) → μ (hull G (σ i) v) = 0) :
    μ Set.univ ≤ ENNReal.ofReal c * ↑(s.filter (fun i => 1 ≤ N (a i))).card := by
  let z (y : Z) : Sim Z 3 → ℤ :=
    if e : ∃ w, Oriented G s a σ y w then e.choose else 0
  have good (y : Z) (e : ∃ w, Oriented G s a σ y w) : Oriented G s a σ y (z y) := by
    simpa only [z, dite_eq_left e] using e.choose_spec
  let f := fun i v => atTime ((descend G).track (σ i) v) 1
  refine count h hn (x := fun i => vertices G (σ i)) (pieces := fun i => G.active (σ i))
    (U := fun i => hull G (σ i)) (D := fun i v y => z y (f i v)) ⟨ht,hv,hd,?_,?_⟩
  · intro i _ v _ y hm
    by_cases e : ∃ w, Oriented G s a σ y w
    · exact (good y e).2.2.1 _ (fun h => hm (image G _ _ h))
    · simp [z,e]
  · filter_upwards [hy] with y e
    obtain ⟨ha,hz,hs,hl⟩ := good y e
    refine one (S := descend G) hc (y := y) (z := z y) ⟨ha,hz,hs,?_⟩
    simp only [origin]
    exact hl

end JSJLocal.Transport
