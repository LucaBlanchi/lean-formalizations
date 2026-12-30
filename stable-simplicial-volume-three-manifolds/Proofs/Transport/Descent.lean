module
public import Proofs.Transport.Lifts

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

variable (G : Lifts B A P D)

def descend : System B A P where
  track := fun τ v => tracePrism G τ v
  active := fun τ => G.active τ
  boundary := G.boundary
  trivial := by
    intro d τ v hv u
    obtain ⟨c,hc,he⟩ := G.trivial τ v hv
    have hh := prism_constant G.convex (G.lift τ v) (z := c.val)
      (fun x => congrArg Cusp.val (he x)) u.1 u.2
    have : (prism G.convex (G.lift τ v) u.1 u.2).1 = c := by
      have hi : Injective (Cusp.val (K := D)) := by
        rintro ⟨x,hx⟩ ⟨y,hy⟩ (h : x = y)
        cases h
        rfl
      exact hi hh
    change G.proj v (prism G.convex (G.lift τ v) u.1 u.2).1 ∈ A
    rwa [this]
  compat := by
    intro d τ j
    obtain ⟨e,he⟩ := G.deck τ j
    refine ⟨e,fun v => ?_⟩
    obtain ⟨L,hL,hp⟩ := he v
    apply ContinuousMap.ext
    intro u
    change G.proj v (prism G.convex (G.lift τ v) u.1 (u.2.map j.succAbove)).1 =
      G.proj (e v) (prism G.convex (G.lift (face τ j) (e v)) u.1 u.2).1
    rw [prism_face]
    exact hp _ _ (prism_linear G.convex _ _ L hL u.1 u.2)

theorem origin (τ : Sim X n) (v : P) :
    atTime ((descend G).track τ v) 0 = original G τ v := by
  apply ContinuousMap.ext
  intro x
  exact congrArg (fun p : Ray D => G.proj v p.1) (prism_ends G.convex (G.lift τ v) x).1

theorem image (τ : Sim X 3) (v : P) :
    Set.range (atTime ((descend G).track τ v) 1) ⊆ hull G τ v := by
  rintro _ ⟨x,rfl⟩
  refine ⟨(prism G.convex (G.lift τ v) 1 x).1,?_,rfl⟩
  rw [(prism_ends G.convex (G.lift τ v) x).2.1]
  exact (prism_ends G.convex (G.lift τ v) x).2.2

end JSJLocal.Transport
