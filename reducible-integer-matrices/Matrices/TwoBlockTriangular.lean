module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section


namespace Matrices
open Matrix

noncomputable def twoBlockFin {k l : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (X : Matrix (Fin k) (Fin l) ℝ) (S : Matrix (Fin l) (Fin l) ℝ) :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (fromBlocks R X 0 S)

theorem twoBlockFin_upper {k l : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (X : Matrix (Fin k) (Fin l) ℝ) (S : Matrix (Fin l) (Fin l) ℝ)
    (hR : R.IsUpperTriangular) (hS : S.IsUpperTriangular) :
    (twoBlockFin R X S).IsUpperTriangular := by
  intro i j hji
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨b,rfl⟩ := finSumFinEquiv.surjective j
  rcases a with a | a <;> rcases b with b | b
  · simpa [twoBlockFin] using hR (show b < a by change b.val < a.val; change b.val < a.val at hji; exact hji)
  · have : False := by change k + b.val < a.val at hji; omega
    exact this.elim
  · simp [twoBlockFin]
  · simpa [twoBlockFin] using hS (show b < a by change b.val < a.val; change k + b.val < k + a.val at hji; omega)

theorem twoBlockFin_diag_pos {k l : ℕ} (R : Matrix (Fin k) (Fin k) ℝ)
    (X : Matrix (Fin k) (Fin l) ℝ) (S : Matrix (Fin l) (Fin l) ℝ)
    (hR : ∀ i, 0 < R i i) (hS : ∀ i, 0 < S i i) (i : Fin (k+l)) :
    0 < twoBlockFin R X S i i := by
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
  rcases a with a | a
  · simpa [twoBlockFin] using hR a
  · simpa [twoBlockFin] using hS a
end Matrices
