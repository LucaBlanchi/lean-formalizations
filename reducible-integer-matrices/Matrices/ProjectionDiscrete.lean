module

public import Matrices.DiscreteImage
public import Matrices.ReducedExistence
public import Matrices.FrameRadius
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public section


namespace Matrices
open Submodule Module

theorem projection_discrete {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Γ : Submodule ℤ E) [DiscreteTopology Γ] (P : Submodule ℝ E)
    [DiscreteTopology (Γ.comap (P.subtype.restrictScalars ℤ))]
    (hs : span ℝ ((Γ.comap (P.subtype.restrictScalars ℤ)) : Set P) = ⊤) :
    DiscreteTopology (Γ.map (Pᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)) := by
  let L := Γ.comap (P.subtype.restrictScalars ℤ)
  obtain ⟨v,_,_,_,hv,hL⟩ := exists_reduced_frame L hs rfl
  let b := basisOfLinearIndependentOfCardEqFinrank' v hv (Fintype.card_fin _)
  have hb : ⇑b = v := by simp [b]
  have := FiniteDimensional.proper ℝ E
  refine discrete_image_of_lift Γ _ (1 + (∑ i, ‖b i‖) / 2) ?_
  intro x hx hq
  obtain ⟨z,hz,hr⟩ := frame_radius b (P.orthogonalProjectionOnto x)
  rw [hb,hL] at hz
  refine ⟨x - (z:E), Γ.sub_mem hx hz, ?_, ?_⟩
  · change Pᗮ.orthogonalProjectionOnto (x - (z:E)) = Pᗮ.orthogonalProjectionOnto x
    rw [map_sub, orthogonalProjectionOnto_orthogonal_apply_eq_zero z.property, sub_zero]
  · change ‖Pᗮ.orthogonalProjectionOnto x‖ ≤ 1 at hq
    rw [orthogonalProjectionOnto_orthogonal] at hq
    change ‖x - (P.orthogonalProjectionOnto x : E)‖ ≤ 1 at hq
    exact (norm_sub_le_norm_sub_add_norm_sub x (P.orthogonalProjectionOnto x : E) z).trans
      (add_le_add hq hr)
end Matrices
