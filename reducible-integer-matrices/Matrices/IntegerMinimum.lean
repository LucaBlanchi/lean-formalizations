module

public import Matrices.EuclideanSection
public import Matrices.IntegerNeighborhood

@[expose] public section


namespace Matrices

theorem euclidean_integer_minimum {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ euclideanIntegerLattice n) (h0 : x ≠ 0) : 1 ≤ ‖x‖ := by
  change euclideanCoordinates n x ∈ realIntegerLattice n at hx
  obtain ⟨z,hz⟩ := mem_realIntegerLattice.mp hx
  have hn : ∃ i, z i ≠ 0 := by
    by_contra! h
    apply h0
    apply (euclideanCoordinates n).injective
    rw [← hz]
    ext i
    simp [h]
  obtain ⟨i,hi⟩ := hn
  have ha : 1 ≤ |(z i : ℝ)| := by
    by_contra! h
    exact hi (int_eq_of_near (b := 0) (by simpa using h))
  have he : x i = (z i : ℝ) := by
    have := congrFun hz i
    simpa [euclideanCoordinates] using this.symm
  exact ha.trans (by simpa [← he] using PiLp.norm_apply_le x i)
end Matrices
