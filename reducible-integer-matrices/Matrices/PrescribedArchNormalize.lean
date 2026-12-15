module

public import Matrices.PrescribedArchIntegral

@[expose] public section

namespace Matrices.Prescribed
open NumberField Matrix Module MeasureTheory
open scoped ENNReal
noncomputable section

variable {E ι : Type} [Field E] [NumberField E] [Fintype ι] [DecidableEq ι] {a : ℕ}

private def homothety (K : Type) [Field K] (t : K) (h : t ≠ 0) : GL (Fin a) K where
  val := t • (1 : Matrix (Fin a) (Fin a) K)
  inv := t⁻¹ • (1 : Matrix (Fin a) (Fin a) K)
  val_inv := by rw [Matrix.smul_mul,Matrix.one_mul,smul_smul,mul_inv_cancel₀ h,one_smul]
  inv_val := by rw [Matrix.smul_mul,Matrix.one_mul,smul_smul,inv_mul_cancel₀ h,one_smul]

theorem archAction_scalar (u : (ι → ℚ) ≃ₗ[ℚ] (Fin a → E)) (t : ℝ) (ht : t ≠ 0) :
    ∃ h,(archAction u h).val = t • (1 : Matrix ι ι ℝ) := by
  let g : ArchPlacesGL E a :=
    (fun _ => homothety ℝ t ht,fun _ => homothety ℂ (t : ℂ) (by exact_mod_cast ht))
  refine ⟨(archGLSplit E a).symm g,?_⟩
  change placeMatrix u (archGLSplit E a ((archGLSplit E a).symm g)) = _
  rw [ContinuousMulEquiv.apply_symm_apply]
  apply Matrix.mulVec_injective
  funext x
  apply (extendedCoordinates u).injective
  rw [placeMatrix_apply,Matrix.smul_mulVec,Matrix.one_mulVec,map_smul]
  apply Prod.ext
  · funext i
    change (t • (1 : Matrix (Fin a) (Fin a) ℝ)) *ᵥ _ = _
    rw [Matrix.smul_mulVec,Matrix.one_mulVec]
    rfl
  · funext i j
    simp only [mixedAct,g,homothety,Matrix.smul_mulVec,Matrix.one_mulVec,
      Prod.smul_snd,Pi.smul_apply,Complex.real_smul,smul_eq_mul]

theorem archAction_normalize (u : (ι → ℚ) ≃ₗ[ℚ] (Fin a → E)) (G : GL ι ℝ) :
    ∃ h, |(G * archAction u h).val.det| = 1 := by
  have hd : 0 < |G.val.det| := abs_pos.mpr (isUnit_iff_ne_zero.mp
    (G.val.isUnit_iff_isUnit_det.mp G.isUnit))
  by_cases hn : Fintype.card ι = 0
  · have := Fintype.card_eq_zero_iff.mp hn
    exact ⟨1,by simp⟩
  let r := |G.val.det|⁻¹ ^ ((Fintype.card ι : ℝ)⁻¹)
  have hr : 0 < r := by unfold r;positivity
  obtain ⟨h,hh⟩ := archAction_scalar u r hr.ne'
  refine ⟨h,?_⟩
  rw [Units.val_mul,hh,Matrix.det_mul,Matrix.det_smul,Matrix.det_one,mul_one,abs_mul,
    abs_pow,abs_of_pos hr]
  unfold r
  rw [Real.rpow_inv_natCast_pow (by positivity) hn,mul_inv_cancel₀ hd.ne']

end
end Matrices.Prescribed
