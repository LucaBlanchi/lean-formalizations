module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

namespace Matrices
open scoped Classical

theorem additive_patch {G : Type*} [Group G] {ι : Type*} {L : ι → Type*}
    [∀ i, Group (L i)] (e : ∀ i, G →* L i) (U : ∀ i, Subgroup (L i)) (H : Subgroup G)
    (htail : ∀ g : G, (∀ i, e i g ∈ U i) → g ∈ H)
    (hlift : ∀ i (a : L i), ∃ g ∈ H, e i g = a ∧ ∀ j, j ≠ i → e j g = 1)
    (g : G) (hg : {i | e i g ∉ U i}.Finite) : g ∈ H := by
  suffices hh : ∀ s : Set ι, s.Finite → ∀ x : G, (∀ i, i ∉ s → e i x ∈ U i) → x ∈ H by
    exact hh _ hg g (by simp)
  intro s hs
  induction s, hs using Set.Finite.induction_on with
  | empty => exact fun x hx => htail x (fun i => hx i (by simp))
  | @insert i t hi _ ih =>
    intro x hx
    obtain ⟨a,ha,he,ht⟩ := hlift i (e i x)
    have h : a⁻¹ * x ∈ H := by
      apply ih
      intro j hj
      by_cases hji : j = i
      · subst j
        simp [he]
      · simpa [ht j hji] using hx j (by simp [hji,hj])
    simpa using H.mul_mem ha h

end Matrices
