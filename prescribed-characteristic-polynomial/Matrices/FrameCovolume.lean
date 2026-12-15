module

public import Matrices.Frame
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section


/-! The fundamental volume of a reduced frame (§2). -/
namespace Matrices.ReducedFrame

open MeasureTheory Submodule Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {v w : Fin n → E} {u : Fin n → Fin n → ℝ}

theorem orthonormal_columns (h : ReducedFrame v w u) :
    Orthonormal ℝ (fun i => ‖w i‖⁻¹ • w i) := by
  constructor
  · intro i
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (h.nz i))]
  · intro i j hij
    rw [real_inner_smul_left, real_inner_smul_right, h.orth i j hij, mul_zero, mul_zero]

theorem normalized_entry (h : ReducedFrame v w u) (i j : Fin n) :
    inner ℝ (‖w i‖⁻¹ • w i) (v j) = u i j * ‖w i‖ := by
  rw [h.repr j, inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_right, real_inner_smul_left, real_inner_self_eq_norm_sq,
      sq, ← mul_assoc ‖w i‖⁻¹, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (h.nz i)), one_mul]
  · intro k _ hki
    rw [real_inner_smul_right, real_inner_smul_left, h.orth i k (Ne.symm hki), mul_zero, mul_zero]
  · simp

theorem normalized_det (h : ReducedFrame v w u) (e : OrthonormalBasis (Fin n) ℝ E)
    (he : ∀ i, e i = ‖w i‖⁻¹ • w i) :
    e.toBasis.det v = ∏ i, ‖w i‖ := by
  have hentry (i j : Fin n) : e.toBasis.toMatrix v i j = u i j * ‖w i‖ := by
    rw [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, he, h.normalized_entry]
  have hu : (e.toBasis.toMatrix v).IsUpperTriangular := by
    intro i j hji
    rw [hentry, h.lower i j hji, zero_mul]
  rw [Basis.det_apply, Matrix.det_of_isUpperTriangular hu]
  simp only [hentry, h.diag, one_mul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem covolume_eq (h : ReducedFrame v w u) (hv : LinearIndependent ℝ v)
    (hd : Module.finrank ℝ E = n) {L : Submodule ℤ E} (hL : span ℤ (Set.range v) = L) :
    ZLattice.covolume L = ∏ i, ‖w i‖ := by
  have hcard : Fintype.card (Fin n) = Module.finrank ℝ E := (Fintype.card_fin n).trans hd.symm
  let b := basisOfLinearIndependentOfCardEqFinrank' v hv hcard
  let e := OrthonormalBasis.mk h.orthonormal_columns
    (h.orthonormal_columns.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge
  have hb : ⇑b = v := by simp [b]
  have he (i : Fin n) : e i = ‖w i‖⁻¹ • w i := by simp [e]
  have hevol : volume.real (ZSpan.fundamentalDomain e.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume),
      measureReal_def, OrthonormalBasis.coe_toBasis, e.volume_parallelepiped, ENNReal.toReal_one]
  have hL' : span ℤ (Set.range b) = L := by rw [hb, hL]
  rw [← hL', ZLattice.covolume_eq_measure_fundamentalDomain _ volume
        (ZSpan.isAddFundamentalDomain b volume), ZSpan.measureReal_fundamentalDomain b volume e.toBasis,
      hevol, mul_one, hb, h.normalized_det e he, abs_of_nonneg (Finset.prod_nonneg (fun _ _ => norm_nonneg _))]

end Matrices.ReducedFrame
