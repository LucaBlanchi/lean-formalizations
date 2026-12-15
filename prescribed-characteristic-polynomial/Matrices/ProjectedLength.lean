module

public import Matrices.ProjectedHeight
public import Matrices.FrameMinima
public import Matrices.EuclideanIntegerBasis

@[expose] public section


namespace Matrices
open Submodule Module

theorem projected_length {n m : ℕ} (W : Submodule ℚ (Fin n → ℚ))
    {v w : Fin m → (euclideanSpan W)ᗮ} {u : Fin m → Fin m → ℝ}
    (h : ReducedFrame v w u) (hs : span ℤ (Set.range v) = projectedLattice W)
    (hd : finrank ℝ (euclideanSpan W)ᗮ = m) (j : Fin m) : ‖w j‖ ≤ (2:ℝ)^m := by
  by_contra! hlarge
  let P := (euclideanSpan W)ᗮ
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have he : span ℝ (Set.range (P.orthogonalProjectionOnto.toLinearMap ∘ b)) = ⊤ := by
    rw [Set.range_comp, ← Submodule.map_span, show span ℝ (Set.range b) = ⊤ from b.toBasis.span_eq,
      Submodule.map_top]
    exact LinearMap.range_eq_top.mpr fun x =>
      ⟨x, P.orthogonalProjectionOnto_mem_subspace_eq_self x⟩
  have hu : span ℝ {x : P | x ∈ span ℤ (Set.range v) ∧ 2^m * ‖x‖ < ‖w j‖} = ⊤ := by
    apply top_unique
    rw [← he]
    apply span_mono
    rintro _ ⟨i,rfl⟩
    constructor
    · rw [hs]
      exact ⟨b i, by rw [← euclideanIntegerLattice_span]; exact subset_span (Set.mem_range_self i),rfl⟩
    · refine lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) ?_) hlarge
      exact (P.norm_orthogonalProjectionOnto_apply_le (b i)).trans_eq (b.orthonormal.1 i)
  have hr := h.small_span_rank j
  rw [hu, finrank_top, hd] at hr
  exact j.isLt.not_ge hr

end Matrices
