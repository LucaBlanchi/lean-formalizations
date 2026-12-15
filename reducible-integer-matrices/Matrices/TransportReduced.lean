module

public import Matrices.LatticeChange

@[expose] public section


namespace Matrices
open Submodule Module

/-- The basis reduction applies after changing the ambient coordinates,
not only to the initial integral lattice. -/
theorem transport_reduced {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (L : Submodule ℤ E) [DiscreteTopology L] (hs : span ℝ (L : Set E) = ⊤)
    (e : E ≃L[ℝ] F) {d : ℕ} (hd : finrank ℝ F = d) :
    ∃ (v w : Fin d → F) (u : Fin d → Fin d → ℝ),
      ReducedFrame v w u ∧ LinearIndependent ℝ v ∧
      span ℤ (Set.range v) = L.map (e.toLinearMap.restrictScalars ℤ) := by
  have := lattice_change_discrete L e
  exact exists_reduced_frame _ (lattice_change_full L hs e) hd
end Matrices
