module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section


namespace Matrices
open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : E ≃L[ℝ] E) (P : Submodule ℝ E)

theorem project_after_change {Q : Submodule ℝ E} (h : ∀ x ∈ P, e x ∈ Q) (x : E) :
    Qᗮ.orthogonalProjectionOnto (e (Pᗮ.orthogonalProjectionOnto x : E)) =
      Qᗮ.orthogonalProjectionOnto (e x) := by
  rw [P.orthogonalProjectionOnto_orthogonal]
  change Qᗮ.orthogonalProjectionOnto (e (x - (P.orthogonalProjectionOnto x : E))) = _
  rw [map_sub, map_sub, orthogonalProjectionOnto_orthogonal_apply_eq_zero
    (h _ (P.orthogonalProjectionOnto x).property), sub_zero]

/-- The change of coordinates induced on orthogonal models of the quotient spaces. -/
noncomputable def quotientChange : Pᗮ ≃L[ℝ] (P.map e.toLinearMap)ᗮ where
  toFun y := (P.map e.toLinearMap)ᗮ.orthogonalProjectionOnto (e y.val)
  invFun z := Pᗮ.orthogonalProjectionOnto (e.symm z.val)
  left_inv y := by
    have hh : ∀ x ∈ P.map e.toLinearMap, e.symm x ∈ P := by
      rintro _ ⟨x,hx,rfl⟩
      change e.symm (e x) ∈ P
      simpa using hx
    dsimp only
    rw [project_after_change e.symm _ hh, e.symm_apply_apply,
      orthogonalProjectionOnto_mem_subspace_eq_self]
  right_inv z := by
    have hh : ∀ x ∈ P, e x ∈ P.map e.toLinearMap := fun x hx => ⟨x,hx,rfl⟩
    dsimp only
    rw [project_after_change e _ hh, e.apply_symm_apply,
      orthogonalProjectionOnto_mem_subspace_eq_self]
  map_add' x y := by simp
  map_smul' c x := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem quotientChange_apply (y : Pᗮ) :
    quotientChange e P y = (P.map e.toLinearMap)ᗮ.orthogonalProjectionOnto (e y.val) := rfl

@[simp] theorem quotientChange_symm_apply (z : (P.map e.toLinearMap)ᗮ) :
    (quotientChange e P).symm z = Pᗮ.orthogonalProjectionOnto (e.symm z.val) := rfl

theorem quotientChange_projection (x : E) :
    quotientChange e P (Pᗮ.orthogonalProjectionOnto x) =
      (P.map e.toLinearMap)ᗮ.orthogonalProjectionOnto (e x) :=
  project_after_change e P (Q := P.map e.toLinearMap) (fun z hz => ⟨z,hz,rfl⟩) x

theorem quotientChange_norm :
    ‖(quotientChange e P).toContinuousLinearMap‖ ≤ ‖e.toContinuousLinearMap‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  exact ((P.map e.toLinearMap)ᗮ.norm_orthogonalProjectionOnto_apply_le (e x.val)).trans
    (e.toContinuousLinearMap.le_opNorm x.val)

theorem quotientChange_symm_norm :
    ‖(quotientChange e P).symm.toContinuousLinearMap‖ ≤ ‖e.symm.toContinuousLinearMap‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  exact (Pᗮ.norm_orthogonalProjectionOnto_apply_le (e.symm x.val)).trans
    (e.symm.toContinuousLinearMap.le_opNorm x.val)

end Matrices
