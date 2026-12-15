module

public import Matrices.NormalizeTriangular
public import Matrices.NumericReducedFrame
public import Matrices.TwoBlockReductionDomain

@[expose] public section


namespace Matrices
open Matrix

theorem reduced_shape_frame {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (hu : R.IsUpperTriangular) (hp : ∀ i, 0 < R i i) (hs : reducedBlockShape R) :
    ReducedFrame (numericV (fun i => R i i) (normalizeUpper R))
      (numericW (fun i => R i i)) (normalizeUpper R) := by
  apply numeric_reduced_frame hp
  · exact normalizeUpper_diag R (fun i => (hp i).ne')
  · intro i j hji
    exact normalizeUpper_upper R hu hji
  · intro i j hij
    rw [normalizeUpper_apply]
    exact hs.1 i j hij
  · intro i j hij
    exact hs.2 i j hij.symm
end Matrices
