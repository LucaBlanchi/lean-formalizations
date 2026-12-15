module

public import Matrices.PrescribedGLHaar
public import Matrices.PrescribedGLIntegral

@[expose] public section

namespace Matrices.Prescribed
open Matrix MeasureTheory
open scoped ENNReal
noncomputable section
local instance sfGaussga (ι κ : Type) [Fintype ι] [Fintype κ] : SFinite (matrixVolume ι κ) := by
  change SFinite (Measure.pi (fun _ : ι => Measure.pi (fun _ : κ => (volume : Measure ℝ))))
  infer_instance


variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

theorem rows_volume :
    MeasurePreserving (fun p : Matrix ι τ ℝ × Matrix κ τ ℝ => fromRows p.1 p.2)
      ((matrixVolume ι τ).prod (matrixVolume κ τ))
      (matrixVolume (ι ⊕ κ) τ) :=
  volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : ι ⊕ κ => τ → ℝ)

theorem cols_volume :
    MeasurePreserving (fun p : Matrix τ ι ℝ × Matrix τ κ ℝ => fromCols p.1 p.2)
      ((matrixVolume τ ι).prod (matrixVolume τ κ))
      (matrixVolume τ (ι ⊕ κ)) := by
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ => ℝ)).symm
  have he : MeasurePreserving e :=
    volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : ι ⊕ κ => ℝ)
  have hh : MeasurePreserving (fun X : τ → (ι → ℝ) × (κ → ℝ) => fun i => e (X i)) :=
    volume_preserving_pi (α' := fun _ => (ι → ℝ) × (κ → ℝ))
      (β' := fun _ => ι ⊕ κ → ℝ) (fun _ => he)
  exact hh.comp (volume_measurePreserving_arrowProdEquivProdArrow
    (ι → ℝ) (κ → ℝ) τ).symm

theorem rows_lintegral {F : Matrix (ι ⊕ κ) τ ℝ → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ G,F G ∂matrixVolume (ι ⊕ κ) τ) =
      ∫⁻ A,∫⁻ B,F (fromRows A B) ∂matrixVolume κ τ ∂matrixVolume ι τ := by
  erw [← rows_volume.map_eq,lintegral_map hf rows_volume.measurable,
    lintegral_prod _ (hf.comp rows_volume.measurable).aemeasurable]
  rfl

theorem block_lintegral {F : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ G,F G ∂matrixVolume (ι ⊕ κ) (ι ⊕ κ)) =
      ∫⁻ P, ∫⁻ C, ∫⁻ B, ∫⁻ D, F (fromBlocks P B C D)
        ∂matrixVolume κ κ ∂matrixVolume ι κ ∂matrixVolume κ ι ∂matrixVolume ι ι := by
  erw [← cols_volume.map_eq,lintegral_map hf cols_volume.measurable,
    lintegral_prod _ (hf.comp cols_volume.measurable).aemeasurable]
  have hm := (hf.comp cols_volume.measurable).lintegral_prod_right'
    (ν := matrixVolume (ι ⊕ κ) κ)
  erw [rows_lintegral hm]
  apply lintegral_congr
  intro P
  apply lintegral_congr
  intro C
  have he : Measurable (fun Q : Matrix (ι ⊕ κ) κ ℝ => F (fromCols (fromRows P C) Q)) :=
    hf.comp (cols_volume.measurable.comp (measurable_const.prodMk measurable_id))
  erw [rows_lintegral he]
  exact lintegral_congr fun B => lintegral_congr fun D => congrArg F
    (by ext i j;rcases i with i|i <;> rcases j with j|j <;> rfl)

variable [DecidableEq ι] [DecidableEq κ]

theorem right_lintegral {P : Matrix ι ι ℝ} (hp : P.det ≠ 0)
    {F : Matrix κ ι ℝ → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ C,F C ∂matrixVolume κ ι) =
      ENNReal.ofReal (|P.det|^Fintype.card κ) *
        ∫⁻ Z,F (Z*P) ∂matrixVolume κ ι := by
  have hm : Measurable (fun Z : Matrix κ ι ℝ => Z*P) :=
    measurable_rect_mul measurable_id measurable_const
  have he : (matrixVolume κ ι).map (fun Z => Z*P) =
      ENNReal.ofReal ((|P.det|^Fintype.card κ)⁻¹) • matrixVolume κ ι := by
    simpa using transport_map (show (1 : Matrix κ κ ℝ).det ≠ 0 by simp) hp
  rw [← lintegral_map hf hm,he,lintegral_smul_measure,smul_eq_mul,← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity),mul_inv_cancel₀ (by positivity),
    ENNReal.ofReal_one,one_mul]

end
end Matrices.Prescribed
