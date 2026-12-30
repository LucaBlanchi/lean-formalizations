module
public import Proofs.Permutations.Names

@[expose] public noncomputable section
namespace SoficEntropy.Permutations
open Function Finset Filter
open scoped Classical

namespace Names

open Equiv Topology
variable {G A : Type} [Group G] {B : ℕ → Type}
    {V : Type} [Fintype V] {π : ∀ p : ℕ, A → B p} {d : (G → A) → (G → A) → ℝ}
    {μ : Set (G → A) → ℝ}

def readout (φ : V → G → A) (v : V) := φ v 1

def bad (π : ∀ p, A → B p) (F : Finset G) (p : ℕ) (σ : G →* Perm V)
    (φ : V → G → A) := univ.filter fun v =>
      ¬ agrees π F p (name σ (readout φ) v) (φ v)

theorem errors {α : ℝ} {F : Finset G} {p : ℕ} (hα : 0 < α)
    (hs : ∀ x y, d x y < α → π p (x 1) = π p (y 1))
    (σ : G →* Perm V) (φ : V → G → A) (δ : ℝ)
    (he : ∀ g ∈ F, ∑ v, d (φ (σ g v)) (fun h => φ v (h*g)) ^ 2 ≤ δ^2 * Fintype.card V) :
    ((bad π F p σ φ).card : ℝ) * α^2 ≤ F.card * δ^2 * Fintype.card V := by
  let D (g : G) (v : V) := d (φ (σ g v)) (fun h => φ v (h*g)) ^ 2
  have hh (v : V) (hv : v ∈ bad π F p σ φ) : α^2 ≤ ∑ g ∈ F, D g v := by
    have hh := (mem_filter.mp hv).2
    unfold agrees at hh
    push Not at hh
    obtain ⟨g,hg,hne⟩ := hh
    refine le_trans ?_ (single_le_sum (f := fun g => D g v)
      (fun _ _ => sq_nonneg _) hg)
    apply pow_le_pow_left₀ hα.le
    exact le_of_not_gt fun h => hne (by simpa [name,readout] using hs _ _ h)
  calc
    _ = ∑ _v ∈ bad π F p σ φ, α^2 := by simp
    _ ≤ ∑ v ∈ bad π F p σ φ, ∑ g ∈ F, D g v := sum_le_sum hh
    _ ≤ ∑ v, ∑ g ∈ F, D g v := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun _ _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
    _ = ∑ g ∈ F, ∑ v, D g v := sum_comm
    _ ≤ ∑ _g ∈ F, δ^2 * Fintype.card V := sum_le_sum he
    _ = F.card * δ^2 * Fintype.card V := by simp [mul_assoc]


end Names

end SoficEntropy.Permutations
