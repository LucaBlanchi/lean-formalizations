module
public import Proofs.Transport.Pull

@[expose] public noncomputable section
namespace JSJLocal.Transport
open Function Finset Filter
open scoped Classical

open Convexity
variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {n : ℕ}
variable {P : Type*} {A : Set Z} {B : Set X}
variable {I R : Type*} [CommRing R] {s : Finset I} {a : I → R} {σ : I → Sim X 3}

theorem eval_local {x : X} {τ : Sim X 3} (h : Local s a σ x τ)
    {w : Sim X 3 → ℤ} (hw : Closed w) (hm : ∀ η : Sim X 3, x ∉ Set.range η → w η = 0) :
    (∑ i ∈ s, a i * (w (σ i) : R)) = (w τ : R) := by
  obtain ⟨d,b,ρ,h⟩ := h
  rw [h (fun η => (w η : R)) (fun η he => by simp [hm η he])]
  refine (congrArg ((w τ : R) + ·) (sum_eq_zero (fun j _ => ?_))).trans (add_zero _)
  rw [← Int.cast_sub, ← Int.cast_add, ← Int.cast_sub, ← Int.cast_add,
    hw, Int.cast_zero,mul_zero]

theorem eval_same (S : System B A P) (h : CycleAt B s a σ)
    (z : Sim Z 3 → ℤ) (hz : Closed z) (ha : ∀ τ : Sim Z 3, Set.range τ ⊆ A → z τ = 0) :
    (∑ i ∈ s, a i * (pull S z 1 (σ i) : R)) =
      ∑ i ∈ s, a i * (pull S z 0 (σ i) : R) := by
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  have hb (τ : Sim X 2) (ht : Set.range τ ⊆ B) : (transgress S z τ : R) = 0 := by
    simp [transgress, transfer, S.boundary τ ht]
  simp only [← mul_sub, ← Int.cast_sub, compare S z hz ha]
  simpa only [Int.cast_sub, Int.cast_add] using h (fun τ => (transgress S z τ : R)) hb

end JSJLocal.Transport
