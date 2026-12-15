module

public import Matrices.IntegerMinimum
public import Matrices.LatticeChange

@[expose] public section


namespace Matrices

theorem transport_integer_minimum {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ (euclideanIntegerLattice n).map (e.toLinearMap.restrictScalars ℤ))
    (h0 : x ≠ 0) : ‖e.symm.toContinuousLinearMap‖⁻¹ ≤ ‖x‖ := by
  obtain ⟨z,hz,rfl⟩ := hx
  have hz0 : z ≠ 0 := by intro h; exact h0 (by rw [h, map_zero])
  have he : 1 ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e z‖ :=
    (euclidean_integer_minimum hz hz0).trans (by
      have := e.symm.toContinuousLinearMap.le_opNorm (e z)
      simpa using this)
  have hn : 0 < ‖e.symm.toContinuousLinearMap‖ := by
    by_contra! h
    have hh := le_antisymm h (norm_nonneg e.symm.toContinuousLinearMap)
    rw [hh, zero_mul] at he
    norm_num at he
  change ‖e.symm.toContinuousLinearMap‖⁻¹ ≤ ‖e z‖
  simpa only [one_div] using (div_le_iff₀ hn).mpr (show 1 ≤ ‖e z‖ * ‖e.symm.toContinuousLinearMap‖ by simpa [mul_comm] using he)
end Matrices
