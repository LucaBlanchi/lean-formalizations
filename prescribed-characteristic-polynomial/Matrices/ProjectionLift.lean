module

public import Matrices.ProjectedHeight

@[expose] public section


namespace Matrices
open Submodule Module
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (P : Submodule ℝ E) (G : Submodule ℝ Pᗮ)

def projectionLift : Submodule ℝ E := G.comap Pᗮ.orthogonalProjectionOnto.toLinearMap

theorem le_projectionLift : P ≤ projectionLift P G := by
  intro x hx
  change Pᗮ.orthogonalProjectionOnto x ∈ G
  rw [Pᗮ.orthogonalProjectionOnto_eq_zero_iff.mpr (by simpa using hx)]
  exact G.zero_mem

theorem projectionLift_mem (x : Pᗮ) : (x : E) ∈ projectionLift P G ↔ x ∈ G := by
  change Pᗮ.orthogonalProjectionOnto x ∈ G ↔ _
  rw [Pᗮ.orthogonalProjectionOnto_mem_subspace_eq_self]

theorem projectionLift_injective : Function.Injective (projectionLift P) := by
  intro G H h
  ext x
  rw [← projectionLift_mem, ← projectionLift_mem P H, h]

def projectionLiftOrth : Gᗮ ≃ₗᵢ[ℝ] (projectionLift P G)ᗮ := by
  let e : Gᗮ →ₗᵢ[ℝ] (projectionLift P G)ᗮ :=
    { toFun := fun x => ⟨x.val.val, by
        intro y hy
        rw [← Pᗮ.inner_orthogonalProjectionOnto_eq_of_mem_right]
        exact x.property _ hy⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      norm_map' := by intros; rfl }
  apply LinearIsometryEquiv.ofSurjective e
  intro x
  have hx : x.val ∈ Pᗮ := fun y hy => x.property y (le_projectionLift P G hy)
  have he : (⟨x.val,hx⟩ : Pᗮ) ∈ Gᗮ := fun y hy =>
    x.property y ((projectionLift_mem P G y).mpr hy)
  exact ⟨⟨_,he⟩,rfl⟩

theorem projectionLift_finrank :
    finrank ℝ (projectionLift P G) = finrank ℝ P + finrank ℝ G := by
  have h := (projectionLiftOrth P G).toLinearEquiv.finrank_eq
  have h₁ := P.finrank_add_finrank_orthogonal
  have h₂ := G.finrank_add_finrank_orthogonal
  have h₃ := (projectionLift P G).finrank_add_finrank_orthogonal
  omega

theorem projectionLift_orthogonalProjection (x : E) :
    projectionLiftOrth P G (Gᗮ.orthogonalProjectionOnto (Pᗮ.orthogonalProjectionOnto x)) =
      (projectionLift P G)ᗮ.orthogonalProjectionOnto x := by
  apply ext_inner_left ℝ
  intro y
  obtain ⟨z,rfl⟩ := (projectionLiftOrth P G).surjective y
  rw [(projectionLiftOrth P G).inner_map_map,
    Gᗮ.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Pᗮ.inner_orthogonalProjectionOnto_eq_of_mem_left,
    (projectionLift P G)ᗮ.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rfl

end
end Matrices
