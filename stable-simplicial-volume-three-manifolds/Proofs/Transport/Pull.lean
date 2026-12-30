module
public import Proofs.Transport.System

@[expose] public noncomputable section
namespace JSJLocal.Transport
open Function Finset Filter
open scoped Classical

open Convexity
variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {n : ℕ}
variable {P : Type*} {A : Set Z} {B : Set X}

variable (S : System B A P) (z : Sim Z 3 → ℤ)

def pull (t : unitInterval) (σ : Sim X 3) : ℤ :=
  transfer S σ fun H => z (atTime H t)

def transgress (σ : Sim X 2) : ℤ := transfer S σ (K z)

theorem pull_closed (hz : Closed z) (ha : ∀ τ : Sim Z 3, Set.range τ ⊆ A → z τ = 0)
    (t : unitInterval) : Closed (pull S z t) := by
  intro σ
  have aux (j : Fin 5) : pull S z t (face σ j) =
      ∑ v ∈ S.active σ, z (face (atTime (S.track σ v) t) j) :=
    side_sum S σ j (fun H => z (atTime H t)) fun H h =>
      ha (atTime H t) (Set.range_subset_iff.mpr fun x => h (t,x))
  simp only [aux, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_eq_zero fun _ _ => hz _

theorem compare (hz : Closed z) (ha : ∀ τ : Sim Z 3, Set.range τ ⊆ A → z τ = 0)
    (σ : Sim X 3) :
    pull S z 1 σ - pull S z 0 σ =
      transgress S z (face σ 0) - transgress S z (face σ 1) +
        transgress S z (face σ 2) - transgress S z (face σ 3) := by
  have aux (j : Fin 4) : transgress S z (face σ j) =
      ∑ v ∈ S.active σ, K z (side (S.track σ v) j) := by
    refine side_sum S σ j _ ?_
    intro H h
    have hc (i : Fin 3) : z (cell H i) = 0 :=
      ha (cell H i) (Set.range_subset_iff.mpr fun x => h (StdSimplex.equivIcc (x.map (splitAt i)), x.map i.predAbove))
    simp [K, hc]
  simp only [aux, pull, transfer, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => coboundary hz _

end JSJLocal.Transport
