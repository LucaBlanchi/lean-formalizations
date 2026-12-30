module
public import Proofs.Permutations.Coarea

@[expose] public noncomputable section
namespace SoficEntropy.Permutations
open Function Finset Filter
open scoped Classical

variable {V : Type} [Fintype V] {n j l : ℕ}
open Equiv
variable {a b : Perm V}

def countLE (f : V → ℝ) (c : ℝ) := univ.filter (fun v => f v ≤ c)

theorem median (f : V → ℝ) : ∃ c : ℝ,
    2 * (univ.filter (fun v => c < f v)).card ≤ Fintype.card V ∧
    2 * (univ.filter (fun v => f v < c)).card ≤ Fintype.card V := by
  cases isEmpty_or_nonempty V with
  | inl he => exact ⟨0, by simp⟩
  | inr h =>
    let T := univ.filter fun v => Fintype.card V ≤ 2 * (countLE f (f v)).card
    have ht : T.Nonempty := by
      obtain ⟨v,hv,hm⟩ := exists_max_image univ f univ_nonempty
      have hh : countLE f (f v) = univ :=
        eq_univ_of_forall (fun w => mem_filter.mpr ⟨mem_univ _,hm w (mem_univ _)⟩)
      exact ⟨v,mem_filter.mpr ⟨hv,by rw [hh, card_univ];omega⟩⟩
    obtain ⟨v,hv,hm⟩ := exists_min_image T f ht
    refine ⟨f v,?_,?_⟩
    · have h1 := (mem_filter.mp hv).2
      have h2 := card_filter_add_card_filter_not (s := univ) (fun w => f w ≤ f v)
      simp only [not_le,card_univ] at h2
      unfold countLE at h1
      omega
    · let L := univ.filter (fun w => f w < f v)
      change 2 * L.card ≤ Fintype.card V
      by_contra! hh
      obtain ⟨w,hw,hmax⟩ := exists_max_image L f (card_pos.mp (by omega))
      have hc : L ⊆ countLE f (f w) := fun x hx =>
        mem_filter.mpr ⟨mem_univ _,hmax x hx⟩
      exact (mem_filter.mp hw).2.not_ge (hm w (mem_filter.mpr ⟨mem_univ _, by
        have := card_le_card hc; omega⟩))

end SoficEntropy.Permutations
