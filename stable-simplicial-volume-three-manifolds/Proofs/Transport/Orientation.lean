module
public import Proofs.Transport.Fundamental

@[expose] public noncomputable section
namespace JSJLocal.Transport
open Function Finset Filter
open scoped Classical

open Convexity
variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {n : ℕ}
variable {P : Type*} {A : Set Z} {B : Set X}
variable {I R : Type*} [CommRing R] {s : Finset I} {a : I → R} {σ : I → Sim X 3}

/-- Local comparison data involve only the maps before straightening,
and one normalized integral orientation cocycle on the target. -/
structure Chart (S : System B A P) (s : Finset I) (a : I → R) (σ : I → Sim X 3)
    (y : Z) (z : Sim Z 3 → ℤ) : Prop where
  interior : y ∉ A
  closed : Closed z
  support : ∀ τ : Sim Z 3, y ∉ Set.range τ → z τ = 0
  localTest : ∃ (x : X) (τ : Sim X 3) (v : P), Local s a σ x τ ∧
    (∀ η : Sim X 3, x ∉ Set.range η → ∀ w,
      y ∉ Set.range (atTime (S.track η w) 0)) ∧
    v ∈ S.active τ ∧ z (atTime (S.track τ v) 0) = 1 ∧
    ∀ w, w ≠ v → y ∉ Set.range (atTime (S.track τ w) 0)

theorem one {S : System B A P} (h : CycleAt B s a σ)
    {y : Z} {z : Sim Z 3 → ℤ} (hc : Chart S s a σ y z) :
    ∑ i ∈ s, a i * ∑ v ∈ S.active (σ i),
      (z (atTime (S.track (σ i) v) 1) : R) = 1 := by
  obtain ⟨x,τ,v,hx,hm,hv,hz,ho⟩ := hc.localTest
  have ha (η : Sim Z 3) (he : Set.range η ⊆ A) : z η = 0 :=
    hc.support η (fun h => hc.interior (he h))
  have hs (η : Sim X 3) (he : x ∉ Set.range η) : pull S z 0 η = 0 :=
    sum_eq_zero fun w _ => hc.support _ (hm η he w)
  simp only [← Int.cast_sum]
  change ∑ i ∈ s, a i * (pull S z 1 (σ i) : R) = 1
  rw [eval_same S h z hc.closed ha, eval_local hx (pull_closed S z hc.closed ha 0) hs]
  unfold pull transfer
  rw [sum_eq_single_of_mem v hv (fun w _ hw => hc.support _ (ho w hw)), hz, Int.cast_one]

end JSJLocal.Transport
