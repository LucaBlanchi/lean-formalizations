module
public import Proofs.Permutations.Errors

@[expose] public noncomputable section
namespace SoficEntropy.Permutations
open Function Finset Filter
open scoped Classical

namespace Names

open Equiv Topology
variable {G A : Type} [Group G] {B : ℕ → Type}
    {V : Type} [Fintype V] {π : ∀ p : ℕ, A → B p} {d : (G → A) → (G → A) → ℝ}
    {μ : Set (G → A) → ℝ}

omit [Group G] in
theorem compare_freq [Nonempty V] {φ ψ : V → G → A} {δ : ℝ} {M : Finset V}
    (hm : (M.card : ℝ) ≤ δ * Fintype.card V) (C : Set (G → A))
    (h : ∀ v, v ∉ M → (φ v ∈ C ↔ ψ v ∈ C)) :
    freq φ C ≤ freq ψ C + δ := by
  let L := univ.filter fun v => φ v ∈ C
  let R := univ.filter fun v => ψ v ∈ C
  have hs : L ⊆ R ∪ M := by
    intro v hv
    by_cases he : v ∈ M
    · exact mem_union_right _ he
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, (h v he).mp (mem_filter.mp hv).2⟩)
  have he : (L.card : ℝ) ≤ R.card + (M.card : ℝ) := by
    exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  have hn : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  unfold freq
  rw [div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']
  exact he.trans (add_le_add_right hm _)

theorem repair_law [Nonempty V] {φ ψ : V → G → A} {t u : Test G} {M : Finset V}
    (ht : t.tol/2 ≥ u.tol) (hs : t.win ⊆ u.win) (hp : t.depth ≤ u.depth)
    (hc : Compatible π d) (hg : Good π μ u φ)
    (hm : (M.card : ℝ) ≤ t.tol/2 * Fintype.card V)
    (h : ∀ v, v ∉ M → agrees π t.win t.depth (ψ v) (φ v)) :
    Good π μ t ψ := by
  intro C hC
  have he (v : V) (hv : v ∉ M) := hC _ _ (h v hv)
  have hh := hg C fun x y h' => hC x y fun g hgt =>
    hc.nested _ _ hp _ _ (h' g (hs hgt))
  have h₁ := compare_freq hm C he
  have h₂ := compare_freq hm C (φ := φ) (ψ := ψ) fun v hv => (he v hv).symm
  rw [abs_le] at hh ⊢
  constructor <;> linarith


end Names

end SoficEntropy.Permutations
