module
public import Proofs.Permutations.LimRate
public import Proofs.Permutations.Exact
@[expose] public noncomputable section
namespace SoficEntropy.Permutations
open Function Finset Filter
open scoped Classical

namespace Names

open Equiv Topology
variable {G A : Type} [Group G] {B : ℕ → Type} [∀ p, Fintype (B p)]
    {V : Type} [Fintype V] {π : ∀ p : ℕ, A → B p} {d : (G → A) → (G → A) → ℝ}
    {μ : Set (G → A) → ℝ}

theorem formula (hc : Compatible π d) {W : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)]
    (σ : ∀ i, G →* Perm (W i)) : entropy π d μ σ = exactRate π μ σ := by
  apply le_antisymm _ (exact_le hc σ)
  refine iSup_le fun ε => ?_
  obtain ⟨F,p,hf⟩ := hc.small ε.val ε.property
  refine le_iSup_of_le p (le_iInf fun t => ?_)
  apply vanish _ _ (Fintype.card (F → B p))
  intro r hr hr' η hη
  obtain ⟨u,hu⟩ := upper_pack (μ := μ) hc hf t hη hr hr'
  exact (iInf_le _ u).trans (lim_bound fun i => hu (σ i))


end Names

end SoficEntropy.Permutations
