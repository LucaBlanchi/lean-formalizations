module

public import Proofs.UniversalField

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v w
variable {X : SSet.{u}} {R : Type v} [CommRing R] {K : Type v} [Field K]
  {V : Type w} [AddCommGroup V] [Module R V] {t m n d e q : ℕ}

open Module

theorem homological (A : X.Subcomplex) (α : homology K A m)
    (hd : Dualizing A (representative A α)) :
    (∀ d ≤ m, FiniteDimensional K (homology K (⊥ : X.Subcomplex) d)) ∧
    ∀ ε, ∑ d ∈ degrees m ε, finrank K (homology K (⊥ : X.Subcomplex) d) ≤ volume A α := by
  constructor
  · intro d he
    obtain ⟨E,_⟩ := Absolute.pairing K X d
    have := (betti_eq _ α _ (represents _ α).2 hd d he).1
    exact (Module.finite_dual_iff K).mp (Module.Finite.of_surjective E.toLinearMap E.surjective)
  · intro ε
    refine le_trans (le_of_eq ?_) (betti_le A α _ (represents A α).2 hd ε)
    apply sum_congr rfl
    intro d _
    obtain ⟨E,_⟩ := Absolute.pairing K X d
    exact (E.finrank_eq.trans Subspace.dual_finrank_eq).symm

end
end CapVolume
