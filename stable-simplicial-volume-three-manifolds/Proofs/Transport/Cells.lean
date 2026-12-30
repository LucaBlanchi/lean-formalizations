module
public import Proofs.Straighten

@[expose] public noncomputable section
namespace JSJLocal.Transport
open Function Finset Filter
open scoped Classical

open Convexity
variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {n : ℕ}

abbrev Δ (d : ℕ) := StdSimplex ℝ (Fin (d + 1))
abbrev Sim (X : Type*) [TopologicalSpace X] (d : ℕ) := C(Δ d, X)
abbrev Hom (X : Type*) [TopologicalSpace X] (d : ℕ) := C(unitInterval × Δ d, X)

def face (σ : Sim X (n+1)) (i : Fin (n+2)) : Sim X n :=
  ⟨fun x => σ (x.map i.succAbove), σ.continuous.comp (StdSimplex.continuous_map ℝ _)⟩

def side (H : Hom Z (n+1)) (i : Fin (n+2)) : Hom Z n :=
  ⟨fun u => H (u.1,u.2.map i.succAbove), H.continuous.comp
    (continuous_fst.prodMk ((StdSimplex.continuous_map ℝ _).comp continuous_snd))⟩

def atTime (H : Hom Z n) (t : unitInterval) : Sim Z n :=
  ⟨fun x => H (t,x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩

def splitAt (i : Fin (n+1)) (j : Fin (n+2)) : Fin 2 := if j.val ≤ i.val then 0 else 1

theorem clock_cont : Continuous (StdSimplex.equivIcc : StdSimplex ℝ (Fin 2) → unitInterval) := by
  apply Continuous.subtype_mk
  exact (continuous_apply (1 : Fin 2)).comp
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 2)).continuous

/-- Cell i has two copies of vertex i, one at each end of the prism. -/
def cell (H : Hom Z n) (i : Fin (n+1)) : Sim Z (n+1) :=
  ⟨fun x => H (StdSimplex.equivIcc (x.map (splitAt i)), x.map i.predAbove),
    H.continuous.comp ((clock_cont.comp (StdSimplex.continuous_map ℝ _)).prodMk
      (StdSimplex.continuous_map ℝ _))⟩

def Closed (z : Sim Z 3 → ℤ) : Prop :=
  ∀ σ : Sim Z 4, z (face σ 0) - z (face σ 1) + z (face σ 2) -
    z (face σ 3) + z (face σ 4) = 0

def K (z : Sim Z 3 → ℤ) (H : Hom Z 2) :=
  z (cell H 0) - z (cell H 1) + z (cell H 2)

variable {P : Type*} {A : Set Z} {B : Set X}
variable {I R : Type*} [CommRing R]

/-- Testing the relative boundary equation against arbitrary two-cochains. -/
def CycleAt (B : Set X) (s : Finset I) (a : I → R) (σ : I → Sim X 3) : Prop :=
  ∀ f : Sim X 2 → R, (∀ τ : Sim X 2, Set.range τ ⊆ B → f τ = 0) →
  ∑ i ∈ s, a i * (f (face (σ i) 0) - f (face (σ i) 1) +
    f (face (σ i) 2) - f (face (σ i) 3)) = 0

/-- After throwing away simplices missing x, the chain differs from the
reference simplex by the boundary of a finite four-chain. -/
def Local (s : Finset I) (a : I → R) (σ : I → Sim X 3) (x : X) (τ : Sim X 3) : Prop :=
  ∃ (d : ℕ) (b : Fin d → R) (ρ : Fin d → Sim X 4),
    ∀ f : Sim X 3 → R, (∀ η : Sim X 3, x ∉ Set.range η → f η = 0) →
      (∑ i ∈ s, a i * f (σ i)) = f τ + ∑ j, b j *
        (f (face (ρ j) 0) - f (face (ρ j) 1) + f (face (ρ j) 2) -
          f (face (ρ j) 3) + f (face (ρ j) 4))

end JSJLocal.Transport
