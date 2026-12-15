module

public import Matrices.Perturbation
public import Mathlib.Data.Finset.Prod

@[expose] public section


namespace Matrices
open Matrix Polynomial

/-- Finite counting step in §4. The cofactor argument must supply persistence
of the factor along the line; the coprime count bounds the target family. -/
theorem primary_shift_count {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    (i : ι) (m : ℕ) (S D : Finset (Matrix ι ι K)) (U : Finset K)
    (primary : ∀ A ∈ S, ∃ f : K[X], f.Monic ∧ Irreducible f ∧
      A.charpoly = f ^ m ∧ ∀ t : K, f ∣ (A + single i i t).charpoly)
    (target : ∀ A ∈ S, ∀ t ∈ U, A + single i i t ∈ D) :
    S.card * U.card ≤ D.card := by
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p => p.1 + single i i p.2) ?_ ?_
  · intro p hp
    obtain ⟨ha,ht⟩ := Finset.mem_product.mp hp
    exact target p.1 ha p.2 ht
  · apply (primary_shift_injOn i m S primary).mono
    intro p hp
    exact ⟨(Finset.mem_product.mp hp).1, Set.mem_univ _⟩

end Matrices
