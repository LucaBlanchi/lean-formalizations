module
public import Proofs.Permutations.Pad

@[expose] public noncomputable section
namespace SoficEntropy.Permutations
open Function Finset Filter
open scoped Classical

variable {V : Type} [Fintype V] {n j l : ℕ}

open Equiv

def failing (s : Finset V) : Finset (Perm V × Perm V) :=
  univ.filter (fun p => 256 * (exits p.1 p.2 s).card < s.card)

theorem one_close (s : Finset V) (a : Perm V) (u : Finset V)
    (hu : u.card ≤ l) (hh : ∀ x ∈ s, a x ∉ s → x ∈ u) :
    a ∈ closeTo s l := by
  refine mem_biUnion.mpr ⟨s.map a.toEmbedding, mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _,card_map _⟩,?_⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  refine le_trans (card_le_card_of_injOn a.symm ?_ a.symm.injective.injOn) hu
  intro y hy
  obtain ⟨hy',hne⟩ := mem_sdiff.mp hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy'
  change a.symm (a x) ∈ u
  rw [Equiv.symm_apply_apply]
  exact hh x hx hne

theorem fail_count (s : Finset V) (h : 2*s.card ≤ Fintype.card V) :
    (failing s).card ≤ ((Fintype.card V).choose (s.card / 256) ^ 2 * (hit s s).card)^2 := by
  let T := closeTo s (s.card/256)
  have he : failing s ⊆ T ×ˢ T := by
    rintro ⟨a,b⟩ hab
    have hh : 256 * (exits a b s).card < s.card := (mem_filter.mp hab).2
    have hu : (exits a b s).card ≤ s.card/256 := by omega
    exact mem_product.mpr ⟨one_close s a _ hu fun _ hx he => mem_filter.mpr ⟨hx,Or.inl he⟩,
      one_close s b _ hu fun _ hx he => mem_filter.mpr ⟨hx,Or.inr he⟩⟩
  refine (card_le_card he).trans ?_
  rw [card_product, ← sq]
  exact Nat.pow_le_pow_left (close_count s (by omega)) 2

end SoficEntropy.Permutations
