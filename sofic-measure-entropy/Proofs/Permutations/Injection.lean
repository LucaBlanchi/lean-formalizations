module
public import Proofs.Permutations.Near

@[expose] public noncomputable section
namespace SoficEntropy.Permutations
open Function Finset Filter
open scoped Classical

namespace Names

open Equiv Topology
variable {G A : Type} [Group G] {B : ℕ → Type} [∀ p, Fintype (B p)]
    {V : Type} [Fintype V] {π : ∀ p : ℕ, A → B p} {d : (G → A) → (G → A) → ℝ}
    {μ : Set (G → A) → ℝ}

variable {ε η : ℝ} {F : Finset G} {p : ℕ}
    {σ : G →* Perm V} {t u : Test G} {S : Finset (V → G → A)}

theorem compressed_card (hf : ∀ x y, agrees π F p x y → d x y < ε)
    (hs : models π d μ u σ ε S) (hne : S.Nonempty)
    (hr : ∀ φ ∈ S, ∃ w ∈ words π μ p t σ,
      (mismatch (center σ F w) (table π F p φ) : ℝ) ≤ η * Fintype.card V) :
    ∃ (w : V → B p) (j : ℕ), w ∈ words π μ p t σ ∧ (j:ℝ) ≤ η * Fintype.card V ∧
      S.card ≤ (words π μ p t σ).card * (SoficEntropy.ball (center σ F w) j).card := by
  let T := words π μ p t σ
  obtain ⟨φ₀,hφ₀⟩ := hne
  obtain ⟨w₀,hw₀,hm₀⟩ := hr φ₀ hφ₀
  let j := ⌊η * Fintype.card V⌋₊
  let L := fun w : V → B p => SoficEntropy.ball (center σ F w) j
  obtain ⟨w,hw,hmax⟩ := exists_max_image T (fun w => (L w).card) ⟨w₀,hw₀⟩
  refine ⟨w,j,hw,Nat.floor_le ((Nat.cast_nonneg _).trans hm₀),?_⟩
  have hi : Set.InjOn (table (V := V) π F p) ↑S := by
    intro φ hφ ψ hψ h
    by_contra hne
    obtain ⟨v,hv⟩ := hs.2 φ hφ ψ hψ hne
    exact hv.not_gt (hf _ _ fun g hg => congrFun (congrFun h v) ⟨g,hg⟩)
  have he : Set.MapsTo (table (V := V) π F p) (↑S) (↑(T.biUnion L)) := by
    intro φ hφ
    obtain ⟨w,hw,hm⟩ := hr φ hφ
    exact mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨mem_univ _,Nat.le_floor hm⟩⟩
  refine (card_le_card_of_injOn _ he hi).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum hmax).trans (by rw [sum_const, smul_eq_mul])


end Names

end SoficEntropy.Permutations
