module

public import Matrices.InverseEigenvalue
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

@[expose] public section


namespace Matrices
open Matrix
noncomputable section

/-- The diagonal-fiber bound, directly for matrices and without hypotheses on the polynomial. -/
theorem matrix_diagonal_fiber_card {K : Type*} [Field K] (n : ℕ)
    (C₀ : Matrix (Fin n) (Fin n) K) (p : Polynomial K)
    (s : Finset (Matrix (Fin n) (Fin n) K))
    (hchar : ∀ A ∈ s, A.charpoly = p)
    (hoff : ∀ A ∈ s, ∀ i j, i ≠ j → A i j = C₀ i j) : s.card ≤ n^n := by
  classical
  by_cases hn : n = 0
  · subst n
    have hs : s.card ≤ 1 := Finset.card_le_one.mpr (by
      intro A _ B _
      ext i
      exact Fin.elim0 i)
    simpa using hs
  by_cases hs : s = ∅
  · simp [hs]
  obtain ⟨A₀,hA₀⟩ := Finset.nonempty_iff_ne_empty.mpr hs
  let diag : Matrix (Fin n) (Fin n) K → Fin n → K := fun A i => A i i
  let C := C₀-diagonal (diag C₀)
  have he (A) (hA : A ∈ s) : diagonal (diag A)+C = A := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [C,diag]
    · simp [C,diag,h,hoff A hA i j h]
  have hi : Set.InjOn diag (s : Set _) := by
    intro A hA B hB hab
    rw [← he A hA,← he B hB,hab]
  have hm : p.Monic := hchar A₀ hA₀ ▸ A₀.charpoly_monic
  have hd : p.natDegree = n := by
    rw [← hchar A₀ hA₀,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
  rw [← Finset.card_image_iff.mpr hi]
  apply inverse_eigenvalue_card C p hm hd (Nat.pos_of_ne_zero hn)
  intro x hx
  obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hx
  rw [he A hA]
  exact hchar A hA

end
end Matrices
