module

public import Matrices.Projection
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section


namespace Matrices
open Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (x : E)

theorem shortest_kernel (hx : x ∈ L) (hx0 : x ≠ 0)
    (hm : ∀ y ∈ L, y ≠ 0 → ‖x‖ ≤ ‖y‖)
    {y : E} (hy : y ∈ L) (hz : dropLine x y = 0) : y ∈ ℤ ∙ x := by
  obtain ⟨z,t,ht,h⟩ := exists_reduced_lift x y
  change y - z • x = (dropLine x y : E) + t • x at h
  rw [hz, Submodule.coe_zero, zero_add] at h
  have he : y - z • x = 0 := by
    by_contra hn
    have hu := hm _ (L.sub_mem hy (L.smul_mem z hx)) hn
    rw [h, norm_smul, Real.norm_eq_abs] at hu
    have hv := mul_le_mul_of_nonneg_right ht (norm_nonneg x)
    linarith [norm_pos_iff.mpr hx0]
  exact mem_span_singleton.mpr ⟨z,(sub_eq_zero.mp he).symm⟩

theorem projected_full (h : span ℝ (L : Set E) = ⊤) :
    span ℝ (L.map (dropLine x) : Set (ℝ ∙ x)ᗮ) = ⊤ := by
  let p := (ℝ ∙ x)ᗮ.orthogonalProjectionOnto.toLinearMap
  change span ℝ (p '' (L : Set E)) = ⊤
  rw [← Submodule.map_span, h, Submodule.map_top]
  apply LinearMap.range_eq_top.mpr
  intro y
  exact ⟨y, (ℝ ∙ x)ᗮ.orthogonalProjectionOnto_mem_subspace_eq_self y⟩

theorem projected_dim [FiniteDimensional ℝ E] {n : ℕ}
    (hd : Module.finrank ℝ E = n+1) (hx : x ≠ 0) :
    Module.finrank ℝ (ℝ ∙ x)ᗮ = n := by
  have : Fact (Module.finrank ℝ E = n+1) := ⟨hd⟩
  exact finrank_orthogonal_span_singleton hx

end Matrices
