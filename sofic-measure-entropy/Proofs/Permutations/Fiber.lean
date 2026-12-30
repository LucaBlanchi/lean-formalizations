module
public import Proofs.Permutations.Subsets

@[expose] public noncomputable section
namespace SoficEntropy.Permutations
open Function Finset Filter
open scoped Classical

variable {V : Type} [Fintype V] {n j l : ℕ}

open Equiv

def hit (s t : Finset V) : Finset (Perm V) :=
  univ.filter (fun a : Perm V => s.map a.toEmbedding = t)

theorem eq_hit (s t u : Finset V) (h : t.card = u.card) :
    (hit s t).card = (hit s u).card := by
  obtain ⟨e,he⟩ := Perm.exists_map_finset_eq t u h
  have eq (a : Perm V) : (e * a) ∈ hit s u ↔ a ∈ hit s t := by
    have hm : s.map (e * a).toEmbedding = (s.map a.toEmbedding).map e.toEmbedding := by
      rw [Finset.map_map];rfl
    simp only [hit,mem_filter,mem_univ,true_and,hm,← he]
    exact map_injective e.toEmbedding |>.eq_iff
  apply card_bij (fun a _ => e * a)
  · exact fun a ha => (eq a).mpr ha
  · exact fun _ _ _ _ h => mul_left_cancel h
  · intro b hb
    exact ⟨e⁻¹*b,(eq _).mp (by simpa using hb),by simp⟩

theorem fiber (s : Finset V) : (Fintype.card V).choose s.card * (hit s s).card =
    Fintype.card (Perm V) := by
  let T := (univ : Finset V).powersetCard s.card
  have he : T.biUnion (hit s) = univ := by
    refine eq_univ_of_forall (fun a => ?_)
    exact mem_biUnion.mpr ⟨s.map a.toEmbedding, mem_powersetCard.mpr
      ⟨subset_univ _,card_map _⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hd : (↑T : Set (Finset V)).PairwiseDisjoint (hit s) := by
    intro t _ u _ hne
    exact disjoint_left.mpr fun _ ht hu =>
      hne ((mem_filter.mp ht).2.symm.trans (mem_filter.mp hu).2)
  rw [← card_univ (α := Perm V), ← he, card_biUnion hd]
  symm
  calc
    _ = ∑ _ ∈ T, (hit s s).card := sum_congr rfl fun _ ht =>
          eq_hit _ _ _ (mem_powersetCard.mp ht).2
    _ = (Fintype.card V).choose s.card * (hit s s).card := by simp [T,card_powersetCard]

end SoficEntropy.Permutations
