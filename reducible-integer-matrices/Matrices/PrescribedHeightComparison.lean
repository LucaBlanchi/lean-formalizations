module

public import Matrices.PrescribedPrefixHeight
public import Matrices.PrescribedBlockDet
public import Matrices.PrescribedBlockSplit

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1300000
variable {r n : ℕ} (m : Fin r → ℕ)
    (γ : GL (Fin (∑ i,m i)) ℤ)

def translatedFlag : GL (BlockIndex m) ℚ :=
  GeneralLinearGroup.map (Int.castRingHom ℚ) (glReindex (orderedBlockIndex m).symm γ)

theorem translatedFlag_QR :
    ∃ Q : Matrix (BlockIndex m) (BlockIndex m) ℝ,Qᵀ*Q = 1 ∧
      (ambientPrincipal _ (translatedFlag m γ)).1.val = Q * qrIntegralFlag m γ := by
  obtain ⟨Q,hQ,h⟩ := integral_qr_decomp γ
  let e := orderedBlockIndex m
  refine ⟨Q.submatrix e e,?_,?_⟩
  · change Qᵀ.submatrix e e * Q.submatrix e e = 1
    rw [submatrix_mul_equiv,hQ,submatrix_one_equiv]
  unfold qrIntegralFlag
  rw [submatrix_mul_equiv,← h]
  ext i j
  change algebraMap ℚ ℝ (γ.val (e i) (e j)) = ((γ.val (e i) (e j) : ℤ) : ℝ)
  rw [map_intCast]

theorem translatedFlag_bounds {P : GL (BlockIndex m) ℝ} (hp : Upper m P.val)
    (hw : P.val * (ambientPrincipal _ (translatedFlag m γ)).1.inv ∈ window (n+1 : ℝ))
    (i : Fin r) (hi : m i ≤ n) :
    |(unpackBlock P.val i i).det| ≤ detCost n * |(unpackBlock (qrIntegralFlag m γ) i i).det| ∧
    |(unpackBlock (qrIntegralFlag m γ) i i).det| ≤ detCost n * |(unpackBlock P.val i i).det| := by
  obtain ⟨Q,hQ,h⟩ := translatedFlag_QR m γ
  let Z := (ambientPrincipal _ (translatedFlag m γ)).1
  let S := (P * Z⁻¹).val * Q
  have he : P.val = S * qrIntegralFlag m γ := by
    unfold S
    rw [Matrix.mul_assoc,← h]
    exact (congrArg Units.val (inv_mul_cancel_right P Z)).symm
  have hx : IsUnit (qrIntegralFlag m γ) := by
    exact isUnit_of_mul_isUnit_right (he ▸ P.isUnit : IsUnit (S * qrIntegralFlag m γ))
  have hq : (Qᵀ)ᵀ * Qᵀ = 1 := by rw [transpose_transpose];exact mul_eq_one_comm.mp hQ
  have hs : frob S ≤ (n+1 : ℝ) := by
    simpa only [transpose_transpose] using
      (frob_orthogonal_right (P*Z⁻¹).val hq).trans_le hw.1
  have hh : frob (Qᵀ*(P*Z⁻¹).inv) ≤ (n+1 : ℝ) := by
    rw [frob_orthogonal_left _ hq,show (P*Z⁻¹).inv = (P*Z⁻¹).val⁻¹ from
      (Matrix.inv_eq_left_inv (P*Z⁻¹).inv_val).symm]
    exact hw.2
  refine ⟨upper_ratio m hp (qrIntegralFlag_triangular m γ) hx he hs i hi,
    upper_ratio m (qrIntegralFlag_triangular m γ) hp P.isUnit ?_ hh i hi⟩
  rw [he,← Matrix.mul_assoc]
  unfold S
  rw [← Matrix.mul_assoc,Matrix.mul_assoc Qᵀ,(P*Z⁻¹).inv_val,Matrix.mul_one,hQ,Matrix.one_mul]

end
end Matrices.Prescribed
