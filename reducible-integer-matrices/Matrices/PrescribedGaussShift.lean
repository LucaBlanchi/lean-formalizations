module

public import Matrices.PrescribedGauss

@[expose] public section
namespace Matrices.Prescribed
open Matrix MeasureTheory
open scoped ENNReal
noncomputable section
local instance sfGaussg2 (ι κ : Type) [Fintype ι] [Fintype κ] : SFinite (matrixVolume ι κ) := by
  change SFinite (Measure.pi (fun _ : ι => Measure.pi (fun _ : κ => (volume : Measure ℝ))))
  infer_instance


variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def gauss (P : Matrix ι ι ℝ) (Z : Matrix κ ι ℝ) (B : Matrix ι κ ℝ)
    (Q : Matrix κ κ ℝ) := fromBlocks P B (Z*P) (Z*B+Q)

theorem det_gauss (P : Matrix ι ι ℝ) (Z : Matrix κ ι ℝ) (B : Matrix ι κ ℝ)
    (Q : Matrix κ κ ℝ) : (gauss P Z B Q).det = P.det*Q.det := by
  have he : gauss P Z B Q = fromBlocks 1 0 Z 1 * fromBlocks P B 0 Q := by
    simp [gauss,fromBlocks_multiply]
  rw [he,det_mul,det_fromBlocks_zero₁₂,det_fromBlocks_zero₂₁,det_one,det_one,one_mul,one_mul]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
private theorem meas_blocks {Ω : Type} [MeasurableSpace Ω]
    {P : Ω → Matrix ι ι ℝ} {B : Ω → Matrix ι κ ℝ}
    {C : Ω → Matrix κ ι ℝ} {Q : Ω → Matrix κ κ ℝ}
    (hp : Measurable P) (hb : Measurable B) (hc : Measurable C) (hq : Measurable Q) :
    Measurable (fun x => fromBlocks (P x) (B x) (C x) (Q x)) := by
  apply Measurable.of_eval_matrix
  intro i j
  rcases i with i|i <;> rcases j with j|j
  · exact hp.eval_matrix
  · exact hb.eval_matrix
  · exact hc.eval_matrix
  · exact hq.eval_matrix

local instance (τ : Type) : MeasurableAdd₂ (Matrix τ τ ℝ) :=
  inferInstanceAs (MeasurableAdd₂ (τ → τ → ℝ))

omit [DecidableEq ι] [DecidableEq κ] in
private theorem gauss_shift {F : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ → ℝ≥0∞}
    (hf : Measurable F) (P : Matrix ι ι ℝ) (Z : Matrix κ ι ℝ) :
    (∫⁻ B,∫⁻ D,F (fromBlocks P B (Z*P) D) ∂matrixVolume κ κ ∂matrixVolume ι κ) =
      ∫⁻ Q,∫⁻ B,F (gauss P Z B Q) ∂matrixVolume ι κ ∂matrixVolume κ κ := by
  trans ∫⁻ B,∫⁻ Q,F (gauss P Z B Q) ∂matrixVolume κ κ ∂matrixVolume ι κ
  · apply lintegral_congr
    intro B
    exact (lintegral_add_left_eq_self (μ := matrixVolume κ κ)
      (fun D => F (fromBlocks P B (Z*P) D)) (Z*B)).symm
  apply lintegral_lintegral_swap
  exact (hf.comp (meas_blocks measurable_const measurable_fst measurable_const
    ((measurable_rect_mul measurable_const measurable_fst).add measurable_snd))).aemeasurable

def jac (κ : Type) [Fintype κ] (P : Matrix ι ι ℝ) :=
  ENNReal.ofReal (|P.det|^Fintype.card κ)

theorem gauss_lintegral {F : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ → ℝ≥0∞}
    (hf : Measurable F) (hz : ∀ G, F G ≠ 0 → G.toBlocks₁₁.det ≠ 0 ∧ G.det ≠ 0) :
    (∫⁻ G,F G ∂matrixVolume (ι ⊕ κ) (ι ⊕ κ)) =
      ∫⁻ P,jac κ P * ∫⁻ Z,∫⁻ Q,jac ι Q * ∫⁻ U,F (gauss P Z (U*Q) Q)
        ∂matrixVolume ι κ ∂matrixVolume κ κ ∂matrixVolume κ ι ∂matrixVolume ι ι := by
  rw [block_lintegral hf]
  apply lintegral_congr
  intro P
  by_cases hp : P.det = 0
  · have hh (B : Matrix ι κ ℝ) (C : Matrix κ ι ℝ) (D : Matrix κ κ ℝ) :
        F (fromBlocks P B C D) = 0 := by
      by_contra he
      exact (hz _ he).1 hp
    simp [gauss,hh]
  have hm : Measurable (fun C => ∫⁻ B, ∫⁻ D,F (fromBlocks P B C D)
      ∂matrixVolume κ κ ∂matrixVolume ι κ) := by
    apply Measurable.lintegral_prod_right
    apply Measurable.lintegral_prod_right
    exact hf.comp (meas_blocks measurable_const measurable_fst.snd
      measurable_fst.fst measurable_snd)
  rw [right_lintegral hp hm]
  congr 1
  apply lintegral_congr
  intro Z
  rw [gauss_shift hf]
  apply lintegral_congr
  intro Q
  by_cases hq : Q.det = 0
  · have hh (B : Matrix ι κ ℝ) : F (gauss P Z B Q) = 0 := by
      by_contra he
      exact (hz _ he).2 (by rw [det_gauss,hq,mul_zero])
    simp [hh]
  exact right_lintegral hq (F := fun B => F (gauss P Z B Q))
    (hf.comp (meas_blocks measurable_const measurable_id measurable_const
      ((measurable_rect_mul measurable_const measurable_id).add measurable_const)))

end
end Matrices.Prescribed
