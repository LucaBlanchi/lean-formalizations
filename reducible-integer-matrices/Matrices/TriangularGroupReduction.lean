module

public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Group.Subgroup.Defs

@[expose] public section

namespace Matrices
open scoped Classical

 theorem triangular_group_reduction {ι G : Type*} [Fintype ι] [Group G]
    {X : ι → Type*} (Λ : Subgroup G) (c : G → ∀ i, X i) (D : ∀ i, Set (X i))
    (level : ι → ℕ)
    (hs : ∀ i x, ∃ γ : Λ, c (γ.val*x) i ∈ D i ∧
      ∀ j, j ≠ i → level j ≤ level i → c (γ.val*x) j = c x j) :
    ∀ x, ∃ γ : Λ, ∀ i, c (γ.val*x) i ∈ D i := by
  suffices ∀ s : Finset ι, ∀ x, ∃ γ : Λ, ∀ i ∈ s, c (γ.val*x) i ∈ D i by
    intro x
    obtain ⟨γ,hγ⟩ := this Finset.univ x
    exact ⟨γ,fun i => hγ i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on_max_value level with
  | empty => intro x;exact ⟨1,by simp⟩
  | insert i s hi hmax ih =>
    intro x
    obtain ⟨γ,hγ⟩ := ih x
    obtain ⟨δ,hδ,hd⟩ := hs i (γ.val*x)
    refine ⟨δ*γ,?_⟩
    intro j hj
    rw [Subgroup.coe_mul,mul_assoc]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hδ
    · rw [hd j (by intro h;subst j;exact hi hj) (hmax j hj)]
      exact hγ j hj

end Matrices
