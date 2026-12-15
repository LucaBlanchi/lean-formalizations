module

public import Mathlib.GroupTheory.GroupAction.Jordan

@[expose] public section

namespace Matrices

open Equiv

theorem exceptional_one_collision {ι R : Type*} [Fintype ι] [DecidableEq ι] (ρ : ι → R)
    (hc : 1 + Nat.card (Set.range ρ) = Fintype.card ι)
    (σ : Perm ι) (hn : σ ≠ 1) (hs : ∀ i, ρ (σ i) = ρ i) :
    σ.IsSwap := by
  classical
  have hh : ∃ i, σ i ≠ i := by
    by_contra! h
    exact hn (Equiv.ext h)
  obtain ⟨i,hi⟩ := hh
  let : Fintype (Set.range ρ) := Set.fintypeRange ρ
  let g : {j // j ≠ i} → Set.range ρ := fun j => ⟨ρ j, Set.mem_range_self _⟩
  have hg : Function.Bijective g := by
    apply (Fintype.bijective_iff_surjective_and_card g).mpr
    constructor
    · rintro ⟨_,j,rfl⟩
      by_cases hj : j = i
      · subst j
        exact ⟨⟨σ i,hi⟩,Subtype.ext (hs i)⟩
      · exact ⟨⟨j,hj⟩,rfl⟩
    · rw [Nat.card_eq_fintype_card] at hc
      rw [Fintype.card_subtype_compl (fun j => j = i)]
      have he : Fintype.card {j // j = i} = 1 := Fintype.card_unique
      omega
  have hf (j : ι) (hj : j ≠ i) (hj' : σ j ≠ i) : σ j = j := by
    exact congrArg Subtype.val (hg.injective
      (show g ⟨σ j,hj'⟩ = g ⟨j,hj⟩ from Subtype.ext (hs j)))
  have he : σ (σ i) = i := by
    by_contra h
    exact hi (σ.injective (hf (σ i) hi h))
  have heq : σ = swap i (σ i) := by
    ext j
    by_cases hj : j = i
    · rw [hj, swap_apply_left]
    by_cases hj' : j = σ i
    · rw [hj', he, swap_apply_right]
    rw [swap_apply_of_ne_of_ne hj hj']
    exact hf _ hj (fun h => hj' (σ.injective (h.trans he.symm)))
  rw [heq]
  exact Perm.swap_isSwap_iff.mpr hi.symm
end Matrices
