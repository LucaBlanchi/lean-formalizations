module

public import Matrices.DiscreteImage
public import Matrices.ReducedLift
public import Matrices.Gap

@[expose] public section

namespace Matrices
open Submodule
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (x : E)

def dropLine : E →ₗ[ℤ] (ℝ ∙ x)ᗮ :=
  (ℝ ∙ x)ᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ

theorem dropLine_self : dropLine x x = 0 := by
  apply (ℝ ∙ x)ᗮ.orthogonalProjectionOnto_eq_zero_iff.mpr
  exact (ℝ ∙ x).le_orthogonal_orthogonal (mem_span_singleton_self x)

theorem lift_projected (hx : x ∈ L) {p : (ℝ ∙ x)ᗮ}
    (hp : p ∈ L.map (dropLine x)) :
    ∃ y ∈ L, dropLine x y = p ∧ ∃ t : ℝ, |t| ≤ 1/2 ∧ y = (p : E) + t • x := by
  obtain ⟨u,hu,rfl⟩ := hp
  obtain ⟨z,t,ht,h⟩ := exists_reduced_lift x u
  refine ⟨u - z • x, L.sub_mem hu (L.smul_mem z hx), ?_, t, ht, h⟩
  rw [map_sub,map_zsmul,dropLine_self,smul_zero,sub_zero]

theorem projected_discrete [ProperSpace E] [DiscreteTopology L] (hx : x ∈ L) :
    DiscreteTopology (L.map (dropLine x)) := by
  apply discrete_image_of_lift L _ (1 + 1/2 * ‖x‖)
  intro u hu hb
  obtain ⟨y,hy,he,t,ht,eq⟩ := lift_projected L x hx
    (show dropLine x u ∈ L.map (dropLine x) from ⟨u,hu,rfl⟩)
  refine ⟨y,hy,he,?_⟩
  rw [eq]
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs]
  exact add_le_add hb (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

theorem projected_minimum (hx : x ∈ L) (hm : ∀ y ∈ L, y ≠ 0 → ‖x‖ ≤ ‖y‖)
    {p : (ℝ ∙ x)ᗮ} (hp : p ∈ L.map (dropLine x)) (hne : p ≠ 0) :
    Real.sqrt 3 / 2 * ‖x‖ ≤ ‖p‖ := by
  obtain ⟨y,hy,he,t,ht,eq⟩ := lift_projected L x hx hp
  have hn : y ≠ 0 := fun h => hne (he.symm.trans (h ▸ map_zero (dropLine x)))
  apply projection_gap (p := (p : E)) _ ht
  · rw [← eq]; exact hm y hy hn
  · exact p.property x (mem_span_singleton_self x)
end
end Matrices
