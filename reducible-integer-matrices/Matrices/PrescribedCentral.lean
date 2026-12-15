module

public import Matrices.PrescribedGaussOrb
public import Matrices.PrescribedFibre
public import Matrices.PrescribedSylvesterDet

@[expose] public section

namespace Matrices.Prescribed
open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise
noncomputable section

variable {ι κ H K : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [MeasurableSpace H] [MeasurableSpace K]

structure Central (A : Matrix ι ι ℝ) (H : Type) [MeasurableSpace H] where
  act : H → Matrix ι ι ℝ
  meas : Measurable act
  regular : ∀ h,(act h).det ≠ 0
  comm : ∀ h,act h * A = A * act h

variable {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}

def Central.bound (L : Central A H) (μ : Measure H) (T : ℝ) (C : ℝ≥0∞) :=
  Dominates (realHaar ι) μ (fun P h => P * L.act h) (fun P => P.det ≠ 0)
    (fun P => P.det ≠ 0 ∧ frob (orb A P) ≤ T) C

theorem Central.orb_eq (L : Central A H) {P : Matrix ι ι ℝ} (hp : P.det ≠ 0) (h : H) :
    orb A (P*L.act h) = orb A P := by
  have hn := isUnit_iff_ne_zero.mpr hp
  have he := isUnit_iff_ne_zero.mpr (L.regular h)
  have hi : (P*L.act h)⁻¹ = (L.act h)⁻¹*P⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (L.act h),Matrix.mul_nonsing_inv _ he,
      Matrix.one_mul,Matrix.mul_nonsing_inv _ hn]
  rw [orb,orb,hi,Matrix.mul_assoc P (L.act h),L.comm,← Matrix.mul_assoc P A,
    Matrix.mul_assoc _ (L.act h),← Matrix.mul_assoc (L.act h),Matrix.mul_nonsing_inv _ he,
    Matrix.one_mul]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem measurable_diag {Ω : Type} [MeasurableSpace Ω]
    {P : Ω → Matrix ι ι ℝ} {Q : Ω → Matrix κ κ ℝ}
    (hp : Measurable P) (hq : Measurable Q) :
    Measurable (fun x => fromBlocks (P x) 0 0 (Q x)) := by
  apply Measurable.of_eval_matrix
  rintro (i|i) (j|j)
  · exact hp.eval_matrix
  · exact measurable_const
  · exact measurable_const
  exact hq.eval_matrix

def Central.sum (L : Central A H) (R : Central B K) :
    Central (fromBlocks A 0 0 B) (H × K) where
  act hk := fromBlocks (L.act hk.1) 0 0 (R.act hk.2)
  meas := measurable_diag (L.meas.comp measurable_fst) (R.meas.comp measurable_snd)
  regular hk := by
    rw [det_fromBlocks_zero₁₂]
    exact mul_ne_zero (L.regular _) (R.regular _)
  comm hk := by simp [fromBlocks_multiply,L.comm,R.comm]

def sepCost (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (T : ℝ) :=
  ENNReal.ofReal (|LinearMap.det (Matrices.sylvester A B)|⁻¹) *
    (ENNReal.ofReal T^(Fintype.card ι * Fintype.card κ) *
      matrixVolume ι κ {X | frob X ≤ 1})

theorem sepCost_eq {P : Matrix ι ι ℝ} {Q : Matrix κ κ ℝ}
    (hp : P.det ≠ 0) (hq : Q.det ≠ 0) {T : ℝ} (ht : 0 < T)
    (h : LinearMap.det (Matrices.sylvester A B) ≠ 0) :
    matrixVolume ι κ {U | frob (U*orb B Q - orb A P*U) ≤ T} = sepCost A B T := by
  let hborel : BorelSpace (Matrix ι κ ℝ) := inferInstanceAs (BorelSpace (ι → κ → ℝ))
  have hd : LinearMap.det (Matrices.sylvester (orb A P) (orb B Q)) =
      LinearMap.det (Matrices.sylvester A B) := by
    apply sylvester_det_similar (P.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hp)).unit
      (Q.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hq)).unit
    · change P * A = P * A * P⁻¹ * P
      rw [Matrix.mul_assoc _ P⁻¹, Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hp), Matrix.mul_one]
    change Q * B = Q * B * Q⁻¹ * Q
    rw [Matrix.mul_assoc _ Q⁻¹, Matrix.nonsing_inv_mul Q (isUnit_iff_ne_zero.mpr hq), Matrix.mul_one]
  change matrixVolume ι κ ((Matrices.sylvester (orb A P) (orb B Q)) ⁻¹'
    {X | frob X ≤ T}) = _
  rw [@Measure.addHaar_preimage_linearMap _ _ _ _ hborel _ (matrixVolume ι κ)
    (matrixVolume_isAddHaarMeasure ι κ) _ (hd.trans_ne h),abs_inv,hd,frob_volume ι κ ht]
  rfl

end
end Matrices.Prescribed
