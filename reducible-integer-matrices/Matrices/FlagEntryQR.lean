module

public import Matrices.FlagEntryHeight
public import Matrices.FlagPrefixDet
public import Matrices.IntegerIncidenceAverage

@[expose] public section


namespace Matrices
open Matrix Module Submodule
noncomputable section
variable {n r : ℕ}

theorem integral_qr_decomp (γ : GL (Fin n) ℤ) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Qᵀ * Q = 1 ∧
      (integralGLMap _ γ).val = Q * qrUpper (integralGLMap _ γ).val := by
  let b := integralColumns γ
  let d := EuclideanSpace.basisFun (Fin n) ℝ
  let e := OrthonormalBasis.mk (qrQ_orthonormal _ b.linearIndependent)
    ((qrQ_orthonormal _ b.linearIndependent).linearIndependent.span_eq_top_of_card_eq_finrank'
      (by simp)).ge
  have ht : e.toBasis.toMatrix b = qrUpper (integralGLMap _ γ).val := by
    unfold qrUpper
    rw [show (fun j => WithLp.toLp 2 ((integralGLMap _ γ).val.col j)) = ⇑b from
      funext fun j => (integralColumns_apply γ j).symm]
    ext i j
    rw [Basis.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply,
      show e i = qrQ b i by simp [e]]
    rfl
  refine ⟨d.toBasis.toMatrix e.toBasis,
    (mem_orthogonalGroup_iff' _ ℝ).mp (d.toMatrix_orthonormalBasis_mem_orthogonal e),?_⟩
  rw [← ht,Basis.toMatrix_mul_toMatrix]
  ext i j
  rw [Basis.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply]
  simp [d,b,integralColumns_apply]

theorem integral_qr_det (γ : GL (Fin n) ℤ) :
    |(qrUpper (integralGLMap _ γ).val).det| = 1 := by
  obtain ⟨Q,hQ,h⟩ := integral_qr_decomp γ
  have hh := congrArg Matrix.det hQ
  rw [det_mul,det_transpose,det_one] at hh
  have hq : |Q.det| = 1 := by
    rw [← Real.sqrt_sq_eq_abs, sq,hh,Real.sqrt_one]
  have hu := integralGLMap_abs_det γ
  conv_lhs at hu => arg 1; arg 1; rw [h]
  rwa [det_mul,abs_mul,hq,one_mul] at hu

theorem flagLevel_mono (m : Fin r → ℕ) : Monotone (flagLevel m) := by
  intro j k hjk
  by_contra! hkj
  have hh := orderedBlockIndex_between m hkj ((orderedBlockIndex m).symm k).2
    ((orderedBlockIndex m).symm j).2
  unfold flagLevel at hh
  simp at hh
  exact hjk.not_gt hh

theorem flagLevel_fiber (m : Fin r → ℕ) (i : Fin r) :
    (Finset.univ.filter (fun u => flagLevel m u = i)).card = m i := by
  have h := (orderedBlockIndex m).sum_comp (fun j => if flagLevel m j = i then 1 else (0:ℕ))
  rw [Fintype.sum_sigma] at h
  rw [show (Finset.univ.filter (fun u => flagLevel m u = i)).card =
    ∑ u with flagLevel m u = i, (1:ℕ) by simp, Finset.sum_filter]
  simpa [flagLevel, Finset.sum_filter] using h.symm

def flagIntMatrix (l : Fin n → Fin r) (γ : GL (Fin n) ℤ) (z : FlagEntry l → ℤ) :=
  γ.val * entryMat l z * (γ⁻¹).val

theorem flagIntMatrix_norm {l : Fin n → Fin r} (hl : Monotone l)
    (γ : GL (Fin n) ℤ) (z : FlagEntry l → ℤ) :
    let R := qrUpper (integralGLMap _ γ).val
    frob ((flagIntMatrix l γ z).map (Int.castRingHom ℝ)) =
      ‖WithLp.toLp 2 (flagEntryTransport l R R⁻¹ *ᵥ fun a => (z a : ℝ))‖ := by
  intro R
  have hR : R.IsUpperTriangular := fun {_ _} h => qrR_upper _ h
  have hu : IsUnit R.det := isUnit_iff_ne_zero.mpr (abs_ne_zero.mp ((integral_qr_det γ) ▸ one_ne_zero))
  let : Invertible R := (R.isUnit_iff_isUnit_det.mpr hu).invertible
  have hs : R⁻¹.IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hR
  have he : (entryMat l z).map (Int.castRingHom ℝ) = entryMat l (fun a => (z a : ℝ)) := by
    ext i j
    by_cases h : l i ≤ l j <;> simp [entryMat,h]
  have hγ := congrArg (fun u : GL (Fin n) ℝ => u.val) ((integralGLMap n).map_inv γ)
  change ((γ⁻¹).val.map (Int.castRingHom ℝ)) = ((integralGLMap n γ)⁻¹).val at hγ
  rw [← entryMat_norm, entryMat_transport l hl hR hs, flagIntMatrix, Matrix.map_mul,
    Matrix.map_mul, he,hγ, ← Matrix.inv_eq_left_inv (Units.inv_mul (integralGLMap n γ))]
  obtain ⟨Q,hQ,h⟩ := integral_qr_decomp γ
  change frob ((integralGLMap n γ).val * _ * _) = _
  rw [h,conjugate_frob_left_orthogonal _ _ hQ]

end
end Matrices
