module

public import Matrices.Counts
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

@[expose] public section


namespace Matrices

variable {n : ℕ}

theorem eigenFamily_subset_reducible (hn : 2 ≤ n) (b : Body) (T : ℝ) :
    family b T (fun A : Mat n => ∃ z : ℤ, A.charpoly.IsRoot (z : ℚ)) ⊆
      family b T (fun A : Mat n => ¬ Irreducible A.charpoly) := by
  intro A h
  obtain ⟨hA, z, hz⟩ := mem_family.mp h
  refine mem_family.mpr ⟨hA, fun hi => ?_⟩
  have hd : A.charpoly.natDegree ≠ 1 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    omega
  exact hi.not_isRoot_of_natDegree_ne_one hd hz

theorem eigenvalueCount_le_reducibleCount (hn : 2 ≤ n) (b : Body) (T : ℝ) :
    eigenvalueCount n b T ≤ reducibleCount n b T :=
  Finset.card_le_card (eigenFamily_subset_reducible hn b T)

/-- Removing the matrices with an integer eigenvalue gives the second counting
function in Theorem 1. -/
theorem card_reducible_without_integer_root (hn : 2 ≤ n) (b : Body) (T : ℝ) :
    (family b T (fun A : Mat n => ¬ Irreducible A.charpoly ∧
      ¬ ∃ z : ℤ, A.charpoly.IsRoot (z : ℚ))).card =
    reducibleCount n b T - eigenvalueCount n b T := by
  classical
  refine Eq.trans ?_ (Finset.card_sdiff_of_subset (eigenFamily_subset_reducible hn b T))
  congr 1
  ext A
  simp only [Finset.mem_sdiff, mem_family]
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, fun h' => h.2.2 h'.2⟩,
    fun h => ⟨h.1.1, h.1.2, fun h' => h.2 ⟨h.1.1, h'⟩⟩⟩

end Matrices
