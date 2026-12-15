module

public import Mathlib.Basic.Real.Basic
public import Matrices.BasisTransitionGL

@[expose] public section


namespace Matrices
open Module

/-- An integral basis of the transformed lattice differs from the
transformed reference basis by an integral unimodular matrix. -/
theorem lattice_basis_change_gl {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    [Module ℝ E] [Module ℝ F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ E) (e : E ≃ₗ[ℝ] F) (b : Basis ι ℤ L)
    (c : Basis ι ℤ (L.map (e.toLinearMap.restrictScalars ℤ))) :
    ∃ γ : Matrix.GeneralLinearGroup ι ℤ, ∀ j,
      (c j : F) = ∑ i, γ i j • e (b i : E) := by
  let eL : L ≃ₗ[ℤ] (L.map (e.toLinearMap.restrictScalars ℤ)) := (e.restrictScalars ℤ).submoduleMap L
  let d : Basis ι ℤ (L.map (e.toLinearMap.restrictScalars ℤ)) := b.map eL
  refine ⟨basisTransitionGL d c, fun j => ?_⟩
  rw [basisTransitionGL_column d c j, Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (basisTransitionGL d c i j) • (d i : F) = _
  rw [show (d i : F) = e (b i : E) by rw [show d i = eL (b i) from Basis.map_apply _ _ _]; rfl]
end Matrices
