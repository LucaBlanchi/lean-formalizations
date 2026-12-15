module

public import Matrices.LocalOrderCount
public import Mathlib.LinearAlgebra.Matrix.Dual

@[expose] public section

namespace Matrices.LocalOrder
noncomputable section

open LinearMap Module

variable {S L : Type} [AddCommGroup S] [AddCommGroup L] {d : ℕ}

theorem dual_injective (f : S →ₗ[ℤ] L) (hi : f.range.toAddSubgroup.index ≠ 0) :
    Function.Injective f.dualMap := by
  intro u v h
  ext x
  let n := f.range.toAddSubgroup.index
  obtain ⟨y,hy⟩ := f.range.toAddSubgroup.nsmul_index_mem x
  have he : u (f y) = v (f y) := DFunLike.congr_fun h y
  rw [hy,map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul] at he
  exact mul_left_cancel₀ (Int.ofNat_ne_zero.mpr hi) he

theorem range_index (b : Basis (Fin d) ℤ S) (c : Basis (Fin d) ℤ L)
    (f : S →ₗ[ℤ] L) (hf : Function.Injective f) :
    f.range.toAddSubgroup.index = (LinearMap.toMatrix b c f).det.natAbs := by
  let e := LinearEquiv.ofInjective f hf
  let v : Basis (Fin d) ℤ f.range.toAddSubgroup := b.map e
  rw [AddSubgroup.index_eq_natAbs_det c _ v,Basis.det_apply]
  congr 2
  ext i j
  rw [Basis.toMatrix_apply,LinearMap.toMatrix_apply]
  rfl

theorem dual_range_index (b : Basis (Fin d) ℤ S) (c : Basis (Fin d) ℤ L)
    (f : S →ₗ[ℤ] L) (hf : Function.Injective f) (hi : f.range.toAddSubgroup.index ≠ 0) :
    f.dualMap.range.toAddSubgroup.index = f.range.toAddSubgroup.index := by
  rw [range_index c.dualBasis b.dualBasis _ (dual_injective f hi),range_index b c _ hf,
    LinearMap.dualMap_def,LinearMap.toMatrix_transpose,Matrix.det_transpose]

end
end Matrices.LocalOrder
