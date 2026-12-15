module

public import Matrices.PrescribedGaussShift

@[expose] public section
namespace Matrices.Prescribed
open Matrix MeasureTheory
open scoped ENNReal
noncomputable section

local instance sfGauss (ι κ : Type) [Fintype ι] [Fintype κ] : SFinite (matrixVolume ι κ) := by
  change SFinite (Measure.pi (fun _ : ι => Measure.pi (fun _ : κ => (volume : Measure ℝ))))
  infer_instance

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem gauss_density (P : Matrix ι ι ℝ) (Z : Matrix κ ι ℝ) (B : Matrix ι κ ℝ)
    (Q : Matrix κ κ ℝ) :
    jac κ P * (jac ι Q * realWeight (gauss P Z B Q)) = realWeight P * realWeight Q := by
  simp only [jac,realWeight,det_gauss,abs_mul,Fintype.card_sum,mul_inv,mul_pow,pow_add]
  by_cases hp : P.det = 0
  · have hh : Fintype.card ι ≠ 0 := by
      intro he
      let _ := Fintype.card_eq_zero_iff.mp he
      simp at hp
    simp [hp,hh]
  by_cases hq : Q.det = 0
  · have hh : Fintype.card κ ≠ 0 := by
      intro he
      let _ := Fintype.card_eq_zero_iff.mp he
      simp at hq
    simp [hq,hh]
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [inv_pow]
  field_simp

omit [DecidableEq ι] [DecidableEq κ] in
theorem gauss_measurable {Ω : Type} [MeasurableSpace Ω]
    {P : Ω → Matrix ι ι ℝ} {U : Ω → Matrix ι κ ℝ}
    {Z : Ω → Matrix κ ι ℝ} {Q : Ω → Matrix κ κ ℝ}
    (hp : Measurable P) (hz : Measurable Z) (hu : Measurable U) (hq : Measurable Q) :
    Measurable (fun x => gauss (P x) (Z x) (U x * Q x) (Q x)) := by
  apply Measurable.of_eval_matrix
  intro i j
  rcases i with i|i <;> rcases j with j|j
  · exact hp.eval_matrix
  · exact (measurable_rect_mul hu hq).eval_matrix
  · exact (measurable_rect_mul hz hp).eval_matrix
  · exact (measurable_rect_mul hz (measurable_rect_mul hu hq)).eval_matrix.add hq.eval_matrix

theorem realHaar_gauss {F : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ → ℝ≥0∞}
    (hf : Measurable F) (hz : ∀ G, F G ≠ 0 → G.toBlocks₁₁.det ≠ 0 ∧ G.det ≠ 0) :
    (∫⁻ G,F G ∂realHaar (ι ⊕ κ)) =
      ∫⁻ Z,∫⁻ P, ∫⁻ Q,∫⁻ U,F (gauss P Z (U*Q) Q)
        ∂matrixVolume ι κ ∂realHaar κ ∂realHaar ι ∂matrixVolume κ ι := by
  let hw (τ : Type) [Fintype τ] [DecidableEq τ] : SFinite (realHaar τ) := by
    unfold realHaar
    infer_instance
  rw [lintegral_lintegral_swap (f := fun Z P => ∫⁻ Q, ∫⁻ U, F (gauss P Z (U*Q) Q)
      ∂matrixVolume ι κ ∂realHaar κ) (by
        apply Measurable.aemeasurable
        apply Measurable.lintegral_prod_right
        apply Measurable.lintegral_prod_right
        exact hf.comp (gauss_measurable measurable_fst.fst.snd measurable_fst.fst.fst
          measurable_snd measurable_fst.snd))]
  have hm : Measurable (fun P => ∫⁻ Z, ∫⁻ Q, ∫⁻ U,F (gauss P Z (U*Q) Q)
      ∂matrixVolume ι κ ∂realHaar κ ∂matrixVolume κ ι) := by
    apply Measurable.lintegral_prod_right
    apply Measurable.lintegral_prod_right
    apply Measurable.lintegral_prod_right
    exact hf.comp (gauss_measurable measurable_fst.fst.fst measurable_fst.fst.snd
      measurable_snd measurable_fst.snd)
  rw [realHaar,lintegral_withDensity_eq_lintegral_mul _ measurable_realWeight hf,
    gauss_lintegral (measurable_realWeight.mul hf) (fun G h => hz G (right_ne_zero_of_mul h)),
    realHaar,lintegral_withDensity_eq_lintegral_mul _ measurable_realWeight hm]
  apply lintegral_congr
  intro P
  simp only [Pi.mul_apply]
  have hj : jac κ P ≠ ⊤ := ENNReal.ofReal_ne_top
  have hwP : realWeight P ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [← lintegral_const_mul' _ _ hj,← lintegral_const_mul' _ _ hwP]
  apply lintegral_congr
  intro Z
  have hn : Measurable (fun Q => ∫⁻ U,F (gauss P Z (U*Q) Q) ∂matrixVolume ι κ) := by
    apply Measurable.lintegral_prod_right
    exact hf.comp (gauss_measurable measurable_const measurable_const measurable_snd measurable_fst)
  rw [realHaar,lintegral_withDensity_eq_lintegral_mul _ measurable_realWeight hn]
  rw [← lintegral_const_mul' _ _ hj,← lintegral_const_mul' _ _ hwP]
  apply lintegral_congr
  intro Q
  simp only [Pi.mul_apply]
  have hj' : jac ι Q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hwQ : realWeight Q ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [← lintegral_const_mul' _ _ hj',← lintegral_const_mul' _ _ hwQ,
      ← lintegral_const_mul' _ _ hj,← lintegral_const_mul' _ _ hwP]
  apply lintegral_congr
  intro U
  rw [← mul_assoc (jac ι Q),← mul_assoc,gauss_density, mul_assoc]

end
end Matrices.Prescribed
