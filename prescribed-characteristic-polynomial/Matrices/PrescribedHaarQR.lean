module

public import Matrices.PrescribedGLIntegral
public import Matrices.FlagCountFin

@[expose] public section

/-! Block QR disintegration with the Haar normalization used for prescriptions. -/
namespace Matrices.Prescribed
open Matrix MeasureTheory Real
open scoped ENNReal
noncomputable section
variable {n : ℕ}

theorem weight_orthogonal {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ orthogonalGroup (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    realWeight (Q * A) = realWeight A := by
  have he := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ)
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at he
  have hh : |Q.det| = 1 := by
    rcases sq_eq_one_iff.mp (show Q.det ^ 2 = 1 by rw [sq];exact he) with h|h <;> simp [h]
  rw [realWeight,Matrix.det_mul,abs_mul,hh,one_mul];rfl

theorem qr_density_cancel (t : Fin n → ℝ) (u : UpperPair n → ℝ) :
    qrFlatDensity t * realWeight (diagonal (exp ∘ t) * unitUpper u) = localDensity t := by
  have hp : 0 < ∏ i,exp (t i) := Finset.prod_pos fun _ _ => exp_pos _
  rw [qrFlatDensity,realWeight,diagonal_unitUpper_abs_det (a:=exp ∘ t) (fun i => exp_pos (t i)),
    Fintype.card_fin,Function.comp_def,← ENNReal.ofReal_mul
      (mul_nonneg (pow_nonneg hp.le _) (Finset.prod_nonneg fun _ _ =>
        Finset.prod_nonneg fun _ _ => by positivity)),mul_right_comm,
      ← mul_pow,mul_inv_cancel₀ hp.ne',one_pow,one_mul]
  rfl

theorem haar_qr {f : Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ g,f (qrUpper g.val) ∂realGLHaar (Fin n)) =
      qrSphereMass n * ∫⁻ t : Fin n → ℝ,localDensity t *
        ∫⁻ u,f (diagonal (exp ∘ t) * unitUpper u) := by
  have hm : Measurable (fun A => f (qrUpper A)) := hf.comp measurable_qrUpper
  rw [(realGL_mass _).lintegral_comp hm,realHaar,
    lintegral_withDensity_eq_lintegral_mul _ measurable_realWeight hm,
    matrix_qr_integral (measurable_realWeight.mul hm)]
  · congr 1
    apply lintegral_congr
    intro t
    have hu : Measurable (fun u => diagonal (exp ∘ t) * unitUpper u) :=
      measurable_rect_mul measurable_const measurable_unitUpper
    change qrFlatDensity t * (∫⁻ u,realWeight (diagonal (exp ∘ t) * unitUpper u) *
      f (qrUpper (diagonal (exp ∘ t) * unitUpper u))) = _
    rw [← lintegral_const_mul (qrFlatDensity t) (show Measurable (fun u => realWeight (diagonal (exp ∘ t) * unitUpper u) * f (qrUpper (diagonal (exp ∘ t) * unitUpper u))) from (measurable_realWeight.comp hu).mul (hm.comp hu)),
      ← lintegral_const_mul (localDensity t) (show Measurable (fun u => f (diagonal (exp ∘ t) * unitUpper u)) from hf.comp hu)]
    apply lintegral_congr
    intro u
    simp only [← mul_assoc,qr_density_cancel,qrUpper_triangular]
  intro Q hQ A
  change realWeight (Q * A) * f (qrUpper (Q*A)) = realWeight A * f (qrUpper A)
  simp only [weight_orthogonal hQ,
    qrUpper_left_orthogonal _ ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ)]

end
end Matrices.Prescribed
