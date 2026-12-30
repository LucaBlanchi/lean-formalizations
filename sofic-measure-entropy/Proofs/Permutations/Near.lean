module
public import Proofs.Permutations.Frequency

@[expose] public noncomputable section
namespace SoficEntropy.Permutations
open Function Finset Filter
open scoped Classical

namespace Names

open Equiv Topology
variable {G A : Type} [Group G] {B : ℕ → Type} [∀ p, Fintype (B p)]
    {V : Type} [Fintype V] {π : ∀ p : ℕ, A → B p} {d : (G → A) → (G → A) → ℝ}
    {μ : Set (G → A) → ℝ}

def table (π : ∀ p, A → B p) (F : Finset G) (p : ℕ) (φ : V → G → A) (v : V)
    (g : F) := π p (φ v g.val)

def center {p : ℕ} (σ : G →* Perm V) (F : Finset G) (w : V → B p) (v : V)
    (g : F) := w (σ g.val v)

theorem repair (hc : Compatible π d) (F : Finset G) (p : ℕ)
    (t : Test G) {η : ℝ} (hη : 0 < η) :
    ∃ u : Test G, ∀ {V : Type} [Fintype V] [Nonempty V] (σ : G →* Perm V)
      {S : Finset (V → G → A)} {ε : ℝ}, models π d μ u σ ε S →
      ∀ φ ∈ S, ∃ w ∈ words π μ p t σ,
        (mismatch (center σ F w) (table π F p φ) : ℝ) ≤ η * Fintype.card V := by
  let W := t.win ∪ F
  let q := max t.depth p
  let β := min (t.tol / 2) η
  have hb : 0 < β := lt_min (half_pos t.pos) hη
  obtain ⟨α,hα,hsep⟩ := hc.separated q
  let δ := min (t.tol / 2) (Real.sqrt (β * α^2 / (W.card + 1)))
  have hδ : 0 < δ := lt_min (half_pos t.pos) (Real.sqrt_pos.mpr (by positivity))
  have hs : W.card * δ^2 ≤ β * α^2 := by
    have hh := pow_le_pow_left₀ hδ.le (min_le_right _ _) 2
    rw [Real.sq_sqrt (by positivity),le_div_iff₀ (by positivity)] at hh
    nlinarith
  let u : Test G := ⟨W,q,δ,hδ⟩
  refine ⟨u,?_⟩
  intro V _ _ σ S ε h φ hφ
  obtain ⟨hg,he⟩ := h.1 φ hφ
  let M := bad π W q σ φ
  have hm : (M.card : ℝ) ≤ β * Fintype.card V := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hα)
    refine (errors (F := W) hα hsep σ φ δ he).trans ?_
    exact (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)).trans_eq (by ring)
  have hv (v : V) (hv : v ∉ M) :
      agrees π W q (name σ (readout φ) v) (φ v) :=
    of_not_not fun h => hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hh : Good π μ t (name σ (readout φ)) :=
    repair_law (min_le_left _ _) subset_union_left (le_max_left _ _) hc hg
      (hm.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)))
      fun v h g hg => hc.nested _ _ (le_max_left _ _) _ _ (hv v h g (mem_union_left _ hg))
  refine ⟨π p ∘ readout φ,mem_filter.mpr ⟨mem_univ _,readout φ,hh,rfl⟩,?_⟩
  refine le_trans ?_ (hm.trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
    (Nat.cast_nonneg _)))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro v hv'
  by_contra he'
  simp only [mem_filter] at hv'
  exact hv'.2 (funext fun g =>
    hc.nested _ _ (le_max_right _ _) _ _ (hv v he' g.val (mem_union_right _ g.property)))


end Names

end SoficEntropy.Permutations
